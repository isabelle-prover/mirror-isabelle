(*  Title:      HOL/Tools/Meson/meson_clausify.ML
    Author:     Jia Meng, Cambridge University Computer Laboratory and NICTA
    Author:     Jasmin Blanchette, TU Muenchen

Transformation of HOL theorems into CNF forms.
*)

signature MESON_CLAUSIFY =
sig
  type clause_options = {new_skolem : bool, combs : bool, refl : bool}
  val new_skolem_var_prefix : string
  val new_nonskolem_var_prefix : string
  val is_zapped_var_name : string -> bool
  val is_quasi_lambda_free : term -> bool
  val introduce_combinators_in_cterm : Proof.context -> cterm -> thm
  val introduce_combinators_in_theorem : Proof.context -> thm -> thm
  val cluster_of_zapped_var_name : string -> (int * (int * int)) * bool
  val ss_only : thm list -> Proof.context -> Proof.context
  val cnf_axiom : Meson.simp_options -> Proof.context -> clause_options -> int -> thm
    -> (thm * term) option * thm list
  val cnf_axiom_deferred : Meson.simp_options -> Proof.context -> clause_options -> int -> thm
    -> thm list * (thm -> thm)
end;

structure Meson_Clausify : MESON_CLAUSIFY =
struct

type clause_options = {new_skolem : bool, combs : bool, refl : bool}

(* the extra "Meson" helps prevent clashes (FIXME) *)
val new_skolem_var_prefix = "MesonSK"
val new_nonskolem_var_prefix = "MesonV"

fun is_zapped_var_name s =
  exists (fn prefix => String.isPrefix prefix s)
         [new_skolem_var_prefix, new_nonskolem_var_prefix]

(**** Transformation of Elimination Rules into First-Order Formulas****)

val cfalse = Thm.cterm_of \<^theory_context>\<open>HOL\<close> \<^term>\<open>False\<close>;
val ctp_false = Thm.cterm_of \<^theory_context>\<open>HOL\<close> (HOLogic.mk_Trueprop \<^term>\<open>False\<close>);

(* Converts an elim-rule into an equivalent theorem that does not have the
   predicate variable. Leaves other theorems unchanged. We simply instantiate
   the conclusion variable to False. (Cf. "transform_elim_prop" in
   "ATP_Util".) *)
fun transform_elim_theorem th =
  (case Thm.concl_of th of    (*conclusion variable*)
    \<^Const_>\<open>Trueprop for \<open>Var (v as (_, \<^Type>\<open>bool\<close>))\<close>\<close> =>
      Thm.instantiate (TVars.empty, Vars.make1 (v, cfalse)) th
  | Var (v as (_, \<^Type>\<open>prop\<close>)) =>
      Thm.instantiate (TVars.empty, Vars.make1 (v, ctp_false)) th
  | _ => th)


(**** SKOLEMIZATION BY INFERENCE (lcp) ****)

fun mk_old_skolem_term_wrapper t =
  let val T = fastype_of t
  in \<^Const>\<open>Meson.skolem T for t\<close> end

fun eta_expand_All_Ex_arg ((cst as (Const _)) $ Abs (s, T, t')) =
    cst $ Abs (s, T, eta_expand_All_Ex_arg t')
  | eta_expand_All_Ex_arg ((cst as (Const (cst_s, cst_T))) $ t') =
    if member (op =) [\<^const_name>\<open>All\<close>, \<^const_name>\<open>Ex\<close>] cst_s then
      cst $ Abs (Name.uu, domain_type (domain_type cst_T),
        incr_boundvars 1 (eta_expand_All_Ex_arg t') $ Bound 0)
    else
      cst $ eta_expand_All_Ex_arg t'
  | eta_expand_All_Ex_arg (Abs (s, T, t')) = Abs (s, T, eta_expand_All_Ex_arg t')
  | eta_expand_All_Ex_arg (t1 $ t2) =
    eta_expand_All_Ex_arg t1 $ eta_expand_All_Ex_arg t2
  | eta_expand_All_Ex_arg t = t

fun beta_eta_in_abs_body (Abs (s, T, t')) = Abs (s, T, beta_eta_in_abs_body t')
  | beta_eta_in_abs_body t = eta_expand_All_Ex_arg (Envir.beta_eta_contract t)


(**** REPLACING ABSTRACTIONS BY COMBINATORS ****)

fun is_quasi_lambda_free \<^Const_>\<open>Meson.skolem _ for _\<close> = true
  | is_quasi_lambda_free (t1 $ t2) =
    is_quasi_lambda_free t1 andalso is_quasi_lambda_free t2
  | is_quasi_lambda_free (Abs _) = false
  | is_quasi_lambda_free _ = true

fun abstract ctxt ct =
  let
      val Abs (_, _, body) = Thm.term_of ct
      val (x, cbody) = Thm.dest_abs_global ct
      val (A, cbodyT) = Thm.dest_funT (Thm.ctyp_of_cterm ct)
      fun makeK () = Thm.instantiate' [SOME A, SOME cbodyT] [SOME cbody] @{thm abs_K}
  in
      case body of
          Const _ => makeK()
        | Free _ => makeK()
        | Var _ => makeK()  (*though Var isn't expected*)
        | Bound 0 => Thm.instantiate' [SOME A] [] @{thm abs_I} (*identity: I*)
        | rator$rand =>
            if Term.is_dependent rator then (*C or S*)
               if Term.is_dependent rand then (*S*)
                 let val crator = Thm.lambda x (Thm.dest_fun cbody)
                     val crand = Thm.lambda x (Thm.dest_arg cbody)
                     val (C, B) = Thm.dest_funT (Thm.dest_ctyp1 (Thm.ctyp_of_cterm crator))
                     val abs_S' = @{thm abs_S}
                       |> instantiate'_normalize [SOME A, SOME B, SOME C] [SOME crator, SOME crand]
                     val (_,rhs) = Thm.dest_equals (Thm.cprop_of abs_S')
                 in
                   Thm.transitive abs_S' (Conv.binop_conv (abstract ctxt) rhs)
                 end
               else (*C*)
                 let val crator = Thm.lambda x (Thm.dest_fun cbody)
                     val crand = Thm.dest_arg cbody
                     val (C, B) = Thm.dest_funT (Thm.dest_ctyp1 (Thm.ctyp_of_cterm crator))
                     val abs_C' = @{thm abs_C}
                       |> instantiate'_normalize [SOME A, SOME B, SOME C] [SOME crator, SOME crand]
                     val (_,rhs) = Thm.dest_equals (Thm.cprop_of abs_C')
                 in
                   Thm.transitive abs_C' (Conv.fun_conv (Conv.arg_conv (abstract ctxt)) rhs)
                 end
            else if Term.is_dependent rand then (*B or eta*)
               if rand = Bound 0 then Thm.eta_conversion ct
               else (*B*)
                 let val crator = Thm.dest_fun cbody
                     val crand = Thm.lambda x (Thm.dest_arg cbody)
                     val (C, B) = Thm.dest_funT (Thm.ctyp_of_cterm crator)
                     val abs_B' = @{thm abs_B}
                      |> instantiate'_normalize [SOME A, SOME B, SOME C] [SOME crator, SOME crand]
                     val (_,rhs) = Thm.dest_equals (Thm.cprop_of abs_B')
                 in Thm.transitive abs_B' (Conv.arg_conv (abstract ctxt) rhs) end
            else makeK ()
        | _ => raise Fail "abstract: Bad term"
  end;

(* Traverse a theorem, replacing lambda-abstractions with combinators. *)
fun introduce_combinators_in_cterm ctxt ct =
  if is_quasi_lambda_free (Thm.term_of ct) then
    Thm.reflexive ct
  else case Thm.term_of ct of
    Abs _ =>
    let
      val (cv, cta) = Thm.dest_abs_global ct
      val (v, _) = dest_Free (Thm.term_of cv)
      val u_th = introduce_combinators_in_cterm ctxt cta
      val cu = Thm.rhs_of u_th
      val comb_eq = abstract ctxt (Thm.lambda cv cu)
    in Thm.transitive (Thm.abstract_rule v cv u_th) comb_eq end
  | _ $ _ =>
    let val (ct1, ct2) = Thm.dest_comb ct in
        Thm.combination (introduce_combinators_in_cterm ctxt ct1)
                        (introduce_combinators_in_cterm ctxt ct2)
    end

fun introduce_combinators_in_theorem ctxt th =
  if is_quasi_lambda_free (Thm.prop_of th) then
    th
  else
    let
      val th = Drule.eta_contraction_rule th
      val eqth = introduce_combinators_in_cterm ctxt (Thm.cprop_of th)
    in Thm.equal_elim eqth th end
    handle THM (msg, _, _) =>
           (warning ("Error in the combinator translation of " ^ Thm.string_of_thm ctxt th ^
              "\nException message: " ^ msg);
            (* A type variable of sort "{}" will make "abstraction" fail. *)
            TrueI)

(*Given an abstraction over n variables, replace the bound variables by free
  ones. Return the body, along with the list of free variables.*)
fun c_variant_abs_multi (ct0, vars) =
      let val (cv,ct) = Thm.dest_abs_global ct0
      in  c_variant_abs_multi (ct, cv::vars)  end
      handle CTERM _ => (ct0, rev vars);

(* Given the definition of a Skolem function, return a theorem to replace
   an existential formula by a use of that function.
   Example: "\<exists>x. x \<in> A \<and> x \<notin> B \<Longrightarrow> sko A B \<in> A \<and> sko A B \<notin> B" *)
fun old_skolem_theorem_of_def ctxt rhs0 =
  let
    val rhs = rhs0 |> Type.legacy_freeze_thaw |> #1 |> Thm.cterm_of ctxt
    val rhs' = rhs |> Thm.dest_arg
    val (ch, frees) = c_variant_abs_multi (rhs', [])
    val (hilbert, cabs) = ch |> Thm.dest_comb |>> Thm.term_of
    val T =
      case hilbert of
        Const (_, Type (\<^type_name>\<open>fun\<close>, [_, T])) => T
      | _ => raise TERM ("old_skolem_theorem_of_def: expected \"Eps\"", [hilbert])
    val cex = Thm.cterm_of ctxt (HOLogic.exists_const T)
    val ex_tm = HOLogic.mk_judgment (Thm.apply cex cabs)
    val conc =
      Drule.list_comb (rhs, frees)
      |> Drule.beta_conv cabs |> HOLogic.mk_judgment
    fun tacf [prem] =
      rewrite_goals_tac ctxt @{thms skolem_def [abs_def]}
      THEN resolve_tac ctxt
        [(prem |> rewrite_rule ctxt @{thms skolem_def [abs_def]})
          RS @{thm someI_ex}] 1
  in
    Goal.prove_internal ctxt [ex_tm] conc tacf
    |> forall_intr_list frees
    |> Thm.forall_elim_vars 0  (*Introduce Vars, but don't discharge defs.*)
    |> Thm.varifyT_global
  end

(* the old-style Skolem term of an existential, over the free variables of its body *)
fun old_skolem_term body =
  fold_rev (absfree o dest_Free) (Misc_Legacy.term_frees body)
    (HOLogic.choice_const (domain_type (fastype_of body)) $ beta_eta_in_abs_body body)
  |> mk_old_skolem_term_wrapper

(**** SKOLEMIZATION OF DEPENDENT EXISTENTIALS ****)

(* An existential depends on an enclosing one if it mentions the variable bound there. Dependent
   existentials get their Skolem functions from a single choice term, since separate old-style
   Skolem terms may grow exponentially, e.g., after "to_definitional_cnf_with_quantifiers"
   below. *)

(* "var" stands for the bound variable in the bodies of enclosing existentials; "root" is the
   index of the outermost existential on which this one depends, directly or indirectly *)
type existential =
  {index : int, var : string * typ, body : term, deps : (string * typ) list, root : int}

(* the existentials of a proposition in order of occurrence *)
fun existentials_of prop : existential list =
  let
    (* "encl": variables and roots of the enclosing existentials, innermost first *)
    fun add encl \<^Const_>\<open>Ex _ for \<open>body as Abs (x, T, p)\<close>\<close> (names, index, exs) =
          let
            val (x', names') = Name.variant x names
            val body_frees = Term.add_frees body []
            val encl_deps = filter (member (op =) body_frees o fst) encl
            val root = (case encl_deps of (_, root) :: _ => root | [] => index)
          in
            add (((x', T), root) :: encl) (subst_bound (Free (x', T), p))
              (names', index + 1,
               {index = index, var = (x', T), body = body, deps = map fst encl_deps, root = root}
                 :: exs)
          end
      | add encl \<^Const_>\<open>All _ for \<open>Abs (x, T, p)\<close>\<close> (names, index, exs) =
          let val (x', names') = Name.variant x names
          in add encl (subst_bound (Free (x', T), p)) (names', index, exs) end
      | add encl \<^Const_>\<open>conj for p q\<close> acc = add encl q (add encl p acc)
      | add encl \<^Const_>\<open>disj for p q\<close> acc = add encl q (add encl p acc)
      | add encl \<^Const_>\<open>Trueprop for p\<close> acc = add encl p acc
      | add _ _ acc = acc
  in rev (#3 (add [] prop (Name.build_context (Term.declare_free_names prop), 0, []))) end

(* examples: variable, dependencies, and root of each existential *)
local
  fun summary prop =
    map (fn {var, deps, root, ...} => (fst var, map fst deps, root)) (existentials_of prop)
in
  val _ = \<^assert> (summary \<^prop>\<open>\<forall>x. \<not> P x \<or> Q x\<close> = [])
  val _ = \<^assert> (summary \<^prop>\<open>\<forall>x. \<not> P x \<or> (\<exists>y. R x y)\<close> = [("y", [], 0)])
  val _ = \<^assert>
    (summary \<^prop>\<open>(\<exists>x. P x) \<and> (\<forall>u. \<exists>y. R u y)\<close> = [("x", [], 0), ("y", [], 1)])
  val _ = \<^assert>
    (summary \<^prop>\<open>\<forall>u. \<exists>y. R u y \<and> (\<exists>z. S y z)\<close> = [("y", [], 0), ("z", ["y"], 0)])
  val _ = \<^assert>
    (summary \<^prop>\<open>\<exists>x. P x \<and> (\<exists>y. R x y \<and> (\<exists>z. S y z))\<close> =
      [("x", [], 0), ("y", ["x"], 0), ("z", ["y"], 0)])
  val _ = \<^assert>
    (summary \<^prop>\<open>(\<exists>x. P x) \<and> (\<forall>u. \<exists>y. R u y \<and> (\<exists>z. S y z))\<close> =
      [("x", [], 0), ("y", [], 1), ("z", ["y"], 1)])
  val _ = \<^assert>
    (summary \<^prop>\<open>\<exists>x. P x \<and> (\<exists>y. Q y)\<close> = [("x", [], 0), ("y", [], 1)])
  val _ = \<^assert>
    (summary \<^prop>\<open>\<exists>x. P x \<and> (\<exists>x. Q x)\<close> = [("x", [], 0), ("xa", [], 1)])
end

(* the type of a function from the given free variables *)
fun args_fun_type args T = fold_rev (fn (_, U) => fn T => \<^Type>\<open>fun U T\<close>) args T

fun app_frees t args = fold (fn arg => fn t => t $ Free arg) args t

(* "\<exists>f. \<forall>args. (\<exists>x. body x) \<longrightarrow> body (f args)", where x is not among the args *)
fun skolem_function_exists ctxt args (x, T) body =
  let
    val fT = args_fun_type args T
    (* derived for a predicate variable first, to keep the terms of the derivation small *)
    val B = (("B", 0), args_fun_type args \<^Type>\<open>fun T \<^Type>\<open>bool\<close>\<close>)
    val B_args = app_frees (Var B) args
    val B_x = absfree (x, T) (B_args $ Free (x, T))
    fun all_intr arg th =
      let val a = Thm.cterm_of ctxt (Free arg)
      in
        Thm.implies_elim
          \<^instantiate>\<open>'a = \<open>Thm.ctyp_of_cterm a\<close> and
              Q = \<open>Thm.lambda a (Thm.dest_arg (Thm.cprop_of th))\<close> in
            lemma \<open>(\<And>a. Q a) \<Longrightarrow> \<forall>a. Q a\<close> for Q :: \<open>'a \<Rightarrow> bool\<close> by (rule allI)\<close>
          (Thm.forall_intr a th)
      end
    val Q =
      absfree (x, fT)
        (fold_rev (fn (y, U) => fn t => HOLogic.mk_all (y, U, t)) args
          (HOLogic.mk_imp
            (HOLogic.exists_const T $ B_x, B_args $ app_frees (Free (x, fT)) args)))
    val witness = fold_rev absfree args (HOLogic.choice_const T $ B_x)
  in
    Thm.implies_elim
      (\<^instantiate>\<open>'a = \<open>Thm.ctyp_of ctxt fT\<close> and Q = \<open>Thm.cterm_of ctxt Q\<close> and
          w = \<open>Thm.cterm_of ctxt witness\<close> in
        lemma \<open>Q w \<Longrightarrow> \<exists>f. Q f\<close> for Q :: \<open>'a \<Rightarrow> bool\<close> by (rule exI)\<close>
       |> Conv.fconv_rule (Thm.beta_conversion true))
      (fold_rev all_intr args
        \<^instantiate>\<open>'a = \<open>Thm.ctyp_of ctxt T\<close> and P = \<open>Thm.cterm_of ctxt B_args\<close> in
          lemma \<open>(\<exists>x. P x) \<longrightarrow> P (SOME x. P x)\<close> for P :: \<open>'a \<Rightarrow> bool\<close> by (blast intro: someI_ex)\<close>)
    |> Thm.instantiate (TVars.empty,
        Vars.make1 (B, Thm.cterm_of ctxt (fold_rev absfree args body)))
    |> Conv.fconv_rule (Thm.beta_conversion true)
  end

(* component i (from 0) of a right-nested k-tuple *)
fun tuple_proj k i p =
  if k = 1 then p
  else if i = 0 then HOLogic.mk_fst p
  else tuple_proj (k - 1) (i - 1) (HOLogic.mk_snd p)

local
  val p = Free ("p", HOLogic.mk_tupleT [\<^Type>\<open>nat\<close>, \<^Type>\<open>bool\<close>, \<^Type>\<open>nat\<close>])
in
  val _ = \<^assert> (tuple_proj 1 0 p = p)
  val _ = \<^assert> (tuple_proj 3 1 p = HOLogic.mk_fst (HOLogic.mk_snd p))
end

(* Skolem theorems for a group of dependent existentials in order of occurrence. The theorems are
   about the components of a fixed tuple p and depend on the hypothesis "Q p"; the second result
   replaces p by "SOME p. Q p" in a theorem and discharges the hypothesis. *)
fun skolem_theorems_of_group ctxt tuple_name (group : existential list) =
  let
    val k = length group

    (* arguments as in old-style Skolem terms: the Frees of the body, in which each dependency
       counts as its arguments *)
    val argss =
      fold (fn {var, body, deps, ...} => fn argss =>
          let
            fun dummy_app dep =
              (Free dep,
               app_frees (Const ("", dummyT)) (the (AList.lookup (op =) argss dep)))
          in
            (var, map dest_Free (Misc_Legacy.term_frees (subst_free (map dummy_app deps) body)))
              :: argss
          end)
        group []
      |> rev

    val names = fold (Term.declare_free_names o #body) group (Variable.names_of ctxt)
    val (fs, names') =
      fold_map (fn ((x, T), args) => fn names =>
          let val (f, names') = Name.variant x names in
            (Free (f, args_fun_type args T), names')
          end)
        argss names
    val apply_funs =
      subst_free (map2 (fn f => fn (var, args) => (Free var, app_frees f args)) fs argss)

    (* "(\<And>f. H f \<Longrightarrow> ?R) \<Longrightarrow> ?R" for each function, and "H f" for the fixed one *)
    val elims =
      map2 (fn {body, ...} => fn (var, args) =>
          skolem_function_exists ctxt args var (apply_funs body) RS @{thm exE})
        group argss
    val specs =
      map2 (fn elim => fn f =>
          (case hd (Thm.prems_of elim) of
            Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, \<^Const_>\<open>Pure.imp for H _\<close>) =>
              subst_bound (f, H)
          | _ => raise THM ("skolem_theorems_of_group", 0, [elim])))
        elims fs

    (* "\<exists>p. Q p", where Q is the conjunction of all "H f" for the components of p *)
    val tuple = HOLogic.mk_tuple fs
    val tupleT = fastype_of tuple
    val p = Free (fst (Name.variant tuple_name names'), tupleT)
    val Q =
      lambda p
        (subst_free
          (map_index (fn (i, f) => (f, mk_old_skolem_term_wrapper (tuple_proj k i p))) fs)
          (foldr1 HOLogic.mk_conj (map HOLogic.dest_Trueprop specs)))
    val Q_ct = Thm.cterm_of ctxt Q
    val ex_tuple_ct = Thm.cterm_of ctxt (HOLogic.exists_const tupleT $ Q)
    fun discharge ((elim, spec), f) th =
      Thm.implies_elim
        (infer_instantiate ctxt
          [(fst (dest_Var (HOLogic.dest_Trueprop (Thm.concl_of elim))), ex_tuple_ct)] elim)
        (Thm.forall_intr (Thm.cterm_of ctxt f) (Thm.implies_intr (Thm.cterm_of ctxt spec) th))
    val ex_tuple =
      Goal.prove_internal ctxt (map (Thm.cterm_of ctxt) specs)
        (Thm.apply \<^cterm>\<open>Trueprop\<close> ex_tuple_ct)
        (fn prems =>
          resolve_tac ctxt
            [Thm.instantiate' [SOME (Thm.ctyp_of ctxt tupleT)]
              [SOME Q_ct, SOME (Thm.cterm_of ctxt tuple)] @{thm exI}] 1 THEN
          rewrite_goals_tac ctxt
            @{thms skolem_def [abs_def] fst_conv [THEN eq_reflection]
              snd_conv [THEN eq_reflection]} THEN
          resolve_tac ctxt [foldr1 (fn (th1, th2) => @{thm conjI} OF [th1, th2]) prems] 1)
      |> fold (fn spec => fn th => Thm.implies_elim th (Thm.assume (Thm.cterm_of ctxt spec))) specs
      |> fold_rev discharge (elims ~~ specs ~~ fs)

    val chosen =
      Thm.implies_elim
        (Thm.instantiate' [SOME (Thm.ctyp_of ctxt tupleT)] [SOME Q_ct]
          @{thm someI_ex}
         |> Conv.fconv_rule (Thm.beta_conversion true))
        ex_tuple

    val p_ct = Thm.cterm_of ctxt p
    val hyp_ct = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (betapply (Q, p)))
    val choice_ct = Thm.cterm_of ctxt (HOLogic.choice_const tupleT $ Q)
    fun conjuncts 1 th = [th]
      | conjuncts n th = (th RS @{thm conjunct1}) :: conjuncts (n - 1) (th RS @{thm conjunct2})
    fun finish th =
      if member (op aconv) (Thm.hyps_of th) (Thm.term_of hyp_ct) then
        Thm.implies_elim
          (Thm.forall_elim choice_ct (Thm.forall_intr p_ct (Thm.implies_intr hyp_ct th))) chosen
      else th
  in
    (map2 (fn th => fn (_, args) =>
        funpow (length args) (fn th => th RS @{thm spec}) th RS @{thm mp})
      (conjuncts k (Thm.assume hyp_ct)) argss,
     finish)
  end

(* Skolem theorems for all existentials of a theorem, later existentials first *)
fun skolem_theorems ctxt ax_no th =
  let
    val exs = existentials_of (Thm.prop_of th)
    fun theorems_of_root root =
      (case filter (fn {root = root', ...} => root' = root) exs of
        [{index, body, ...}] =>
          ([(index, old_skolem_theorem_of_def ctxt (old_skolem_term body))], I)
      | group =>
          let
            val (ths, finish) =
              skolem_theorems_of_group ctxt
                ("sko_" ^ string_of_int ax_no ^ "_" ^ string_of_int root) group
          in (map #index group ~~ ths, finish) end)
    val results = map theorems_of_root (distinct (op =) (map #root exs))
  in
    (map snd (sort (int_ord o apply2 fst o swap) (maps fst results)),
     fn th => fold (fn (_, finish) => finish) results th)
  end

fun to_definitional_cnf_with_quantifiers ctxt th =
  let
    val eqth = CNF.make_cnfx_thm ctxt (HOLogic.dest_Trueprop (Thm.prop_of th))
    val eqth = eqth RS @{thm eq_reflection}
    val eqth = eqth RS @{thm TruepropI}
  in Thm.equal_elim eqth th end

fun zapped_var_name ((ax_no, cluster_no), skolem) index_no s =
  (if skolem then new_skolem_var_prefix else new_nonskolem_var_prefix) ^
  "_" ^ string_of_int ax_no ^ "_" ^ string_of_int cluster_no ^ "_" ^
  string_of_int index_no ^ "_" ^ Name.desymbolize (SOME false) s

fun cluster_of_zapped_var_name s =
  let val get_int = the o Int.fromString o nth (space_explode "_" s) in
    ((get_int 1, (get_int 2, get_int 3)),
     String.isPrefix new_skolem_var_prefix s)
  end

fun rename_bound_vars_to_be_zapped ax_no =
  let
    fun aux (cluster as (cluster_no, cluster_skolem)) index_no pos t =
      case t of
        (t1 as Const (s, _)) $ Abs (s', T, t') =>
        if s = \<^const_name>\<open>Pure.all\<close> orelse s = \<^const_name>\<open>All\<close> orelse
           s = \<^const_name>\<open>Ex\<close> then
          let
            val skolem = (pos = (s = \<^const_name>\<open>Ex\<close>))
            val (cluster, index_no) =
              if skolem = cluster_skolem then (cluster, index_no)
              else ((cluster_no ||> cluster_skolem ? Integer.add 1, skolem), 0)
            val s' = zapped_var_name cluster index_no s'
          in t1 $ Abs (s', T, aux cluster (index_no + 1) pos t') end
        else
          t
      | (t1 as Const (s, _)) $ t2 $ t3 =>
        if s = \<^const_name>\<open>Pure.imp\<close> orelse s = \<^const_name>\<open>HOL.implies\<close> then
          t1 $ aux cluster index_no (not pos) t2 $ aux cluster index_no pos t3
        else if s = \<^const_name>\<open>HOL.conj\<close> orelse
                s = \<^const_name>\<open>HOL.disj\<close> then
          t1 $ aux cluster index_no pos t2 $ aux cluster index_no pos t3
        else
          t
      | (t1 as Const (s, _)) $ t2 =>
        if s = \<^const_name>\<open>Trueprop\<close> then
          t1 $ aux cluster index_no pos t2
        else if s = \<^const_name>\<open>Not\<close> then
          t1 $ aux cluster index_no (not pos) t2
        else
          t
      | _ => t
  in aux ((ax_no, 0), true) 0 true end

fun zap pos ct =
  ct
  |> (case Thm.term_of ct of
        Const (s, _) $ Abs _ =>
        if s = \<^const_name>\<open>Pure.all\<close> orelse s = \<^const_name>\<open>All\<close> orelse
           s = \<^const_name>\<open>Ex\<close> then
          Thm.dest_comb #> snd #> Thm.dest_abs_global #> snd #> zap pos
        else
          Conv.all_conv
      | Const (s, _) $ _ $ _ =>
        if s = \<^const_name>\<open>Pure.imp\<close> orelse s = \<^const_name>\<open>implies\<close> then
          Conv.combination_conv (Conv.arg_conv (zap (not pos))) (zap pos)
        else if s = \<^const_name>\<open>conj\<close> orelse s = \<^const_name>\<open>disj\<close> then
          Conv.combination_conv (Conv.arg_conv (zap pos)) (zap pos)
        else
          Conv.all_conv
      | Const (s, _) $ _ =>
        if s = \<^const_name>\<open>Trueprop\<close> then Conv.arg_conv (zap pos)
        else if s = \<^const_name>\<open>Not\<close> then Conv.arg_conv (zap (not pos))
        else Conv.all_conv
      | _ => Conv.all_conv)

fun ss_only ths ctxt = Simplifier.clear_simpset (put_simpset HOL_basic_ss ctxt) |> Simplifier.add_simps ths

(* Converts an Isabelle theorem into NNF. *)
fun nnf_axiom simp_options new_skolem ax_no th ctxt =
  let
    val th =
      th |> transform_elim_theorem
         |> zero_var_indexes
         |> new_skolem ? Thm.forall_intr_vars
    val (th, ctxt) = Variable.import true [th] ctxt |>> snd |>> the_single
    val th = th |> Conv.fconv_rule (Object_Logic.atomize ctxt)
                |> Meson.cong_extensionalize_thm ctxt
                |> Meson.abs_extensionalize_thm ctxt
                |> Meson.make_nnf simp_options ctxt
  in
    if new_skolem then
      let
        val pull_out =
          simplify (ss_only @{thms all_simps[symmetric]} ctxt) o Meson.skolemize simp_options ctxt
        val discharger_th = th |> pull_out
        val discharger_th =
          discharger_th |> Meson.has_too_many_clauses ctxt (Thm.concl_of discharger_th)
                           ? (to_definitional_cnf_with_quantifiers ctxt
                              #> pull_out)
        val zapped_th =
          discharger_th |> Thm.prop_of |> rename_bound_vars_to_be_zapped ax_no
          |> Thm.cterm_of ctxt
          |> zap true
        val fixes =
          [] |> Term.add_free_names (Thm.prop_of zapped_th)
             |> filter is_zapped_var_name
        val ctxt' = ctxt |> Variable.add_fixes_direct fixes
        val fully_skolemized_t =
          zapped_th |> singleton (Variable.export ctxt' ctxt)
                    |> Thm.cprop_of |> Thm.dest_equals |> snd |> Thm.term_of
      in
        if exists_subterm (fn Var ((s, _), _) =>
                              String.isPrefix new_skolem_var_prefix s
                            | _ => false) fully_skolemized_t then
          let
            val (fully_skolemized_ct, ctxt) =
              yield_singleton (Variable.import_terms true) fully_skolemized_t ctxt
              |>> Thm.cterm_of ctxt
          in
            (SOME (discharger_th, fully_skolemized_ct),
             (Thm.assume fully_skolemized_ct, ctxt))
          end
       else
         (NONE, (th, ctxt))
      end
    else
      (NONE, (th |> Meson.has_too_many_clauses ctxt (Thm.concl_of th)
                    ? to_definitional_cnf_with_quantifiers ctxt, ctxt))
  end

(* Convert a theorem to CNF, with additional premises due to skolemization. With "defer", the
   clauses of a theorem without type variables keep the placeholders of Skolem functions together
   with their hypotheses; the second result replaces them in a theorem derived from the clauses. *)
fun gen_cnf_axiom defer simp_options ctxt0 {new_skolem, combs, refl} ax_no th =
  let
    val (opt, (nnf_th, ctxt1)) = nnf_axiom simp_options new_skolem ax_no th ctxt0
    fun clausify th =
      if new_skolem then
        (Meson.make_cnf [] th ctxt1, I)
      else
        let
          val (skolem_ths, finish) = skolem_theorems ctxt1 ax_no th
          val hyps = maps Thm.hyps_of skolem_ths
          val defer' =
            defer andalso not (null hyps) andalso null (Term.add_tfrees (Thm.prop_of th) [])
          val (cnf_ths, ctxt2) =
            ctxt1
            (* fixed placeholders do not prevent the generalization of types later *)
            |> not defer' ? Variable.add_fixes_direct (fold Term.add_free_names hyps [])
            |> fold Variable.declare_term hyps
            |> Meson.make_cnf skolem_ths th
        in
          if defer' then
            ((cnf_ths, ctxt2), finish)
          else
            ((map finish cnf_ths, ctxt2), I)
        end
    val ((cnf_ths, ctxt2), finish) = clausify nnf_th
    fun intr_imp ct th =
      \<^instantiate>\<open>i = \<open>Thm.cterm_of ctxt2 (HOLogic.mk_nat ax_no)\<close> in
        lemma (schematic) \<open>skolem (COMBK P i) \<Longrightarrow> P\<close> for i :: nat
          by (rule iffD2 [OF skolem_COMBK_iff])\<close>
      RS Thm.implies_intr ct th
  in
    ((opt |> Option.map (I #>> singleton (Variable.export ctxt2 ctxt0)
                        ##> (Thm.term_of #> HOLogic.dest_Trueprop
                             #> singleton (Variable.export_terms ctxt2 ctxt0))),
      cnf_ths |> map (combs ? introduce_combinators_in_theorem ctxt2
                      #> (case opt of SOME (_, ct) => intr_imp ct | NONE => I))
              |> Variable.export ctxt2 ctxt0
              |> Meson.finish_cnf refl
              |> map (Thm.close_derivation \<^here>)),
     finish)
  end

fun cnf_axiom simp_options ctxt0 options ax_no th =
  fst (gen_cnf_axiom false simp_options ctxt0 options ax_no th)
  handle THM _ => (NONE, [])

fun cnf_axiom_deferred simp_options ctxt0 options ax_no th =
  apfst snd (gen_cnf_axiom true simp_options ctxt0 options ax_no th)
  handle THM _ => ([], I)


(**** EXAMPLES ****)

(* the context of an assumed fact with fixed variables *)
fun context_of fact =
  \<^context>
  |> Variable.add_fixes_direct (Term.add_free_names (Thm.term_of fact) [])
  |> Variable.declare_term (Thm.term_of fact)


(*** NNF ***)

local
  fun nnf new_skolem ctxt th = nnf_axiom Meson.simp_options_all_true new_skolem 0 th ctxt

  (* Does a theorem have the given negation normal form, where existentials are kept? *)
  fun check_nnf_thm th prop =
    (case nnf false \<^context> th of
      (NONE, (nnf_th, _)) => Thm.prop_of nnf_th aconv prop
    | _ => false)

  fun check_nnf fact prop =
    (case nnf false (context_of fact) (Thm.assume fact) of
      (NONE, (nnf_th, _)) => Thm.prop_of nnf_th aconv prop
    | _ => false)

  (* Does a fact have the given prenex normal form with all existentials in front, and the
     given matrix for the new Skolemization? *)
  fun check_nnf_new_skolem fact (prenex, matrix) =
    (case nnf true (context_of fact) (Thm.assume fact) of
      (SOME (prenex_th, matrix_ct), (nnf_th, _)) =>
        Thm.prop_of prenex_th aconv prenex andalso Thm.term_of matrix_ct aconv matrix andalso
        Thm.prop_of nnf_th aconv matrix
    | _ => false)
in
  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>\<forall>x::nat. P x \<longrightarrow> Q x\<close>
      \<^prop>\<open>\<forall>x::nat. \<not> P x \<or> Q x\<close>)

  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>\<not> (\<forall>x::nat. P x \<longrightarrow> (\<exists>y::nat. R x y))\<close>
      \<^prop>\<open>\<exists>x::nat. P x \<and> (\<forall>y::nat. \<not> R x y)\<close>)

  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>(\<forall>x::nat. P x) \<longleftrightarrow> A\<close>
      \<^prop>\<open>((\<exists>x::nat. \<not> P x) \<or> A) \<and> (\<not> A \<or> (\<forall>x::nat. P x))\<close>)

  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>(if A then B else C) \<and> (\<exists>!x::nat. P x)\<close>
      \<^prop>\<open>((\<not> A \<or> B) \<and> (A \<or> C)) \<and> (\<exists>x::nat. P x \<and> (\<forall>y. \<not> P y \<or> y = x))\<close>)

  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>(\<And>x::nat. P x \<Longrightarrow> Q x) \<Longrightarrow> A\<close>
      \<^prop>\<open>(\<exists>x::nat. P x \<and> \<not> Q x) \<or> A\<close>)

  val _ = \<^assert>
    (check_nnf \<^cprop>\<open>f = (\<lambda>x::nat. Suc x)\<close>
      \<^prop>\<open>\<forall>x::nat. f x = Suc x\<close>)

  val _ = \<^assert>
    (check_nnf_thm @{thm exE}
      \<^prop>\<open>(\<forall>x::'a. \<not> P x) \<or> (\<exists>x::'a. P x)\<close>)

  val _ = \<^assert>
    (check_nnf_new_skolem \<^cprop>\<open>\<forall>x::nat. P x \<longrightarrow> (\<exists>y::nat. R x y)\<close>
      (\<^prop>\<open>\<exists>y. \<forall>x::nat. \<not> P x \<or> R x (y x :: nat)\<close>,
       \<^prop>\<open>\<not> P (MesonV_0_1_0_x :: nat) \<or> R MesonV_0_1_0_x (MesonSK_0_0_0_y MesonV_0_1_0_x :: nat)\<close>))
end


(*** CNF ***)

local
  val options = {new_skolem = false, combs = true, refl = true}
  fun has_placeholder t = exists (String.isPrefix "sko_" o fst) (Term.add_frees t [])

  fun cnf fact =
    let val ctxt = context_of fact
    in
      (fst (cnf_axiom_deferred Meson.simp_options_all_true ctxt options 0 (Thm.assume fact)),
       snd (cnf_axiom Meson.simp_options_all_true ctxt options 0 (Thm.assume fact)))
    end

  (* Does a fact have the given clauses in terms of placeholders for the tuples of Skolem
     functions, with the given hypotheses that specify the placeholders? *)
  fun check_cnf fact (clauses, hyps) =
    let
      val (deferred, direct) = cnf fact
      fun choose hyp =
        let
          val p = Free (the (find_first (String.isPrefix "sko_" o fst) (Term.add_frees hyp [])))
        in
          subst_free
            [(p, HOLogic.choice_const (fastype_of p) $ lambda p (HOLogic.dest_Trueprop hyp))]
        end
      fun eq_props (ts, us) =
        eq_list (op aconv) (map Envir.eta_contract ts, map Envir.eta_contract us)
    in
      eq_props (map Thm.prop_of deferred, clauses) andalso
      eq_props (filter has_placeholder (distinct (op aconv) (maps Thm.hyps_of deferred)), hyps)
      andalso eq_props (map Thm.prop_of direct, map (fold choose hyps) clauses)
    end

  fun check_cnf_without_placeholders fact =
    let val (deferred, direct) = cnf fact
    in
      eq_list Thm.eq_thm_prop (deferred, direct) andalso
      not (exists has_placeholder (maps Thm.hyps_of deferred))
    end
in
  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>\<forall>x::nat. P x \<longrightarrow> Q x\<close>
      (\<^props_pat>\<open>\<open>\<not> P ?x \<or> Q ?x\<close> for P Q :: \<open>nat \<Rightarrow> bool\<close>\<close>, []))

  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>\<forall>x::nat. P x \<longrightarrow> (\<exists>y::nat. R x y)\<close>
      (\<^props_pat>\<open>\<open>\<not> P ?x \<or> R ?x (skolem (\<lambda>R x. SOME y. R x y) R ?x)\<close> for
          P :: \<open>nat \<Rightarrow> bool\<close> and R :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close>\<close>,
       []))

  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>(\<exists>x::nat. P x) \<and> (\<forall>u::nat. \<exists>y::nat. R u y)\<close>
      (\<^props_pat>\<open>\<open>P (skolem Eps P)\<close> and \<open>R ?u (skolem (\<lambda>R u. SOME y. R u y) R ?u)\<close> for
          P :: \<open>nat \<Rightarrow> bool\<close> and R :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close>\<close>,
       []))

  (* the Skolem functions for y and z are the components of the pair sko_0_0: fact 0, group of
     existential 0; the last proposition is the hypothesis *)
  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>\<forall>u::nat. \<exists>y::nat. R u y \<and> (\<exists>z::nat. S y z)\<close>
      (chop 2
        \<^props_pat>\<open>\<open>R ?u (skolem (fst sko_0_0) R S ?u)\<close> and
          \<open>S (skolem (fst sko_0_0) R S ?u) (skolem (snd sko_0_0) R S ?u)\<close> and
          \<open>(\<forall>R S u. (\<exists>y. R u y \<and> (\<exists>z. S y z)) \<longrightarrow>
              R u (skolem (fst sko_0_0) R S u) \<and> (\<exists>z. S (skolem (fst sko_0_0) R S u) z)) \<and>
            (\<forall>R S u. (\<exists>z. S (skolem (fst sko_0_0) R S u) z) \<longrightarrow>
              S (skolem (fst sko_0_0) R S u) (skolem (snd sko_0_0) R S u))\<close> for
          R S :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close> and sko_0_0\<close>))

  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>\<exists>x::nat. P x \<and> (\<exists>y::nat. R x y \<and> (\<exists>z::nat. S y z))\<close>
      (chop 3
        \<^props_pat>\<open>\<open>P (skolem (fst sko_0_0) P R S)\<close> and
          \<open>R (skolem (fst sko_0_0) P R S) (skolem (fst (snd sko_0_0)) P R S)\<close> and
          \<open>S (skolem (fst (snd sko_0_0)) P R S) (skolem (snd (snd sko_0_0)) P R S)\<close> and
          \<open>(\<forall>P R S. (\<exists>x. P x \<and> (\<exists>y. R x y \<and> (\<exists>z. S y z))) \<longrightarrow>
              P (skolem (fst sko_0_0) P R S) \<and>
              (\<exists>y. R (skolem (fst sko_0_0) P R S) y \<and> (\<exists>z. S y z))) \<and>
            (\<forall>P R S. (\<exists>y. R (skolem (fst sko_0_0) P R S) y \<and> (\<exists>z. S y z)) \<longrightarrow>
              R (skolem (fst sko_0_0) P R S) (skolem (fst (snd sko_0_0)) P R S) \<and>
              (\<exists>z. S (skolem (fst (snd sko_0_0)) P R S) z)) \<and>
            (\<forall>P R S. (\<exists>z. S (skolem (fst (snd sko_0_0)) P R S) z) \<longrightarrow>
              S (skolem (fst (snd sko_0_0)) P R S) (skolem (snd (snd sko_0_0)) P R S))\<close> for
          P :: \<open>nat \<Rightarrow> bool\<close> and R S :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close> and sko_0_0\<close>))

  val _ = \<^assert>
    (check_cnf \<^cprop>\<open>(\<exists>x::nat. P x) \<and> (\<forall>u::nat. \<exists>y::nat. R u y \<and> (\<exists>z::nat. S y z))\<close>
      (chop 3
        \<^props_pat>\<open>\<open>P (skolem Eps P)\<close> and
          \<open>R ?u (skolem (fst sko_0_1) R S ?u)\<close> and
          \<open>S (skolem (fst sko_0_1) R S ?u) (skolem (snd sko_0_1) R S ?u)\<close> and
          \<open>(\<forall>R S u. (\<exists>y. R u y \<and> (\<exists>z. S y z)) \<longrightarrow>
              R u (skolem (fst sko_0_1) R S u) \<and> (\<exists>z. S (skolem (fst sko_0_1) R S u) z)) \<and>
            (\<forall>R S u. (\<exists>z. S (skolem (fst sko_0_1) R S u) z) \<longrightarrow>
              S (skolem (fst sko_0_1) R S u) (skolem (snd sko_0_1) R S u))\<close> for
          P :: \<open>nat \<Rightarrow> bool\<close> and R S :: \<open>nat \<Rightarrow> nat \<Rightarrow> bool\<close> and sko_0_1\<close>))

  val _ = \<^assert>
    (check_cnf_without_placeholders
      \<^cprop>\<open>\<forall>u::'a. \<exists>y::'a. R u y \<and> (\<exists>z::'a. S y z)\<close>)
end

end;
