(*  Title:      HOL/Tools/Qelim/cooper.ML
    Author:     Amine Chaieb, TU Muenchen
    Author:     Martin Desharnais-Schäfer, LMU München

Presburger arithmetic by Cooper's algorithm.
*)

signature COOPER =
sig
  type entry
  val get: Proof.context -> entry
  val del: term list -> attribute
  val add: term list -> attribute
  exception COOPER of string
  val conv: Proof.context -> conv
  val tac: bool -> thm list -> thm list -> Proof.context -> int -> tactic
end;

structure Cooper: COOPER =
struct

exception COOPER of string;

type entry = simpset * term list;

val allowed_consts =
  [\<^term>\<open>(+) :: int => _\<close>, \<^term>\<open>(+) :: nat => _\<close>,
   \<^term>\<open>(-) :: int => _\<close>, \<^term>\<open>(-) :: nat => _\<close>,
   \<^term>\<open>(*) :: int => _\<close>, \<^term>\<open>(*) :: nat => _\<close>,
   \<^term>\<open>(div) :: int => _\<close>, \<^term>\<open>(div) :: nat => _\<close>,
   \<^term>\<open>(mod) :: int => _\<close>, \<^term>\<open>(mod) :: nat => _\<close>,
   \<^term>\<open>HOL.conj\<close>, \<^term>\<open>HOL.disj\<close>, \<^term>\<open>HOL.implies\<close>,
   \<^term>\<open>(=) :: int => _\<close>, \<^term>\<open>(=) :: nat => _\<close>, \<^term>\<open>(=) :: bool => _\<close>,
   \<^term>\<open>(<) :: int => _\<close>, \<^term>\<open>(<) :: nat => _\<close>,
   \<^term>\<open>(<=) :: int => _\<close>, \<^term>\<open>(<=) :: nat => _\<close>,
   \<^term>\<open>(dvd) :: int => _\<close>, \<^term>\<open>(dvd) :: nat => _\<close>,
   \<^term>\<open>abs :: int => _\<close>,
   \<^term>\<open>max :: int => _\<close>, \<^term>\<open>max :: nat => _\<close>,
   \<^term>\<open>min :: int => _\<close>, \<^term>\<open>min :: nat => _\<close>,
   \<^term>\<open>uminus :: int => _\<close>, (*@ {term "uminus :: nat => _"},*)
   \<^term>\<open>Not\<close>, \<^term>\<open>Suc\<close>,
   \<^term>\<open>Ex :: (int => _) => _\<close>, \<^term>\<open>Ex :: (nat => _) => _\<close>,
   \<^term>\<open>All :: (int => _) => _\<close>, \<^term>\<open>All :: (nat => _) => _\<close>,
   \<^term>\<open>nat\<close>, \<^term>\<open>int\<close>,
   \<^term>\<open>Num.One\<close>, \<^term>\<open>Num.Bit0\<close>, \<^term>\<open>Num.Bit1\<close>,
   \<^term>\<open>Num.numeral :: num => int\<close>, \<^term>\<open>Num.numeral :: num => nat\<close>,
   \<^term>\<open>0::int\<close>, \<^term>\<open>1::int\<close>, \<^term>\<open>0::nat\<close>, \<^term>\<open>1::nat\<close>,
   \<^term>\<open>True\<close>, \<^term>\<open>False\<close>];

structure Data = Generic_Data
(
  type T = simpset * term list;
  val empty = (HOL_ss, allowed_consts);
  fun merge ((ss1, ts1), (ss2, ts2)) =
    (Simplifier.merge_ss (ss1, ss2), Library.merge (op aconv) (ts1, ts2));
);

val get = Data.get o Context.Proof;

fun add ts = Thm.declaration_attribute (fn th => fn context =>
  context |> Data.map (fn (ss, ts') =>
     (Simplifier.simpset_map (Context.proof_of context) (Simplifier.add_simp th) ss,
      merge (op aconv) (ts', ts))))

fun del ts = Thm.declaration_attribute (fn th => fn context =>
  context |> Data.map (fn (ss, ts') =>
     (Simplifier.simpset_map (Context.proof_of context) (Simplifier.del_simp th) ss,
      subtract (op aconv) ts' ts)))

val simp_thms_ss =
  HOL_basic_ss
  |> Simplifier.simpset_map \<^context> (Simplifier.add_simps @{thms simp_thms});

fun simp_thms_conv ctxt = Simplifier.rewrite (put_simpset simp_thms_ss ctxt);
val FWD = Drule.implies_elim_list;

val true_tm = \<^cterm>\<open>True\<close>;
val false_tm = \<^cterm>\<open>False\<close>;
val presburger_ss = (*TODO: avoid arbitrary starting point for simpset*)
  \<^context> |> Simplifier.add_simps @{thms zdvd1_eq} |> Simplifier.del_simps @{thms disj_not1}
  |> Simplifier.simpset_of
val lin_ss =
  presburger_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps @{thms dvd_eq_mod_eq_0 add.assoc [where 'a = int] add.commute [where 'a = int] add.left_commute [where 'a = int]
      mult.assoc [where 'a = int] mult.commute [where 'a = int] mult.left_commute [where 'a = int]});

val iT = HOLogic.intT
val bT = HOLogic.boolT;
val dest_number = HOLogic.dest_number #> snd;
val perhaps_number = try dest_number;
val is_number = can dest_number;

val unity_coeff_ex = Thm.instantiate' [SOME \<^ctyp>\<open>int\<close>] [] @{thm "unity_coeff_ex"};

val [dvd_uminus, dvd_uminus'] = @{thms "uminus_dvd_conv"};

val eval_ss =
  presburger_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.del_simps @{thms insert_iff bex_triv});
fun eval_simp_conv ctxt = Simplifier.rewrite (put_simpset eval_ss ctxt);

val int_times_conv = Numeral_Conv.times_neg_conv \<^ctyp>\<open>int\<close>;
val int_eq_conv = Numeral_Conv.eq_neg_conv \<^ctyp>\<open>int\<close>;
val int_dvd_conv = Numeral_Conv.dvd_neg_conv \<^ctyp>\<open>int\<close>;
val int_less_conv = Numeral_Conv.less_neg_conv \<^ctyp>\<open>int\<close>;
val int_le_conv = Numeral_Conv.le_neg_conv \<^ctyp>\<open>int\<close>;
val int_plus_conv = Numeral_Conv.plus_neg_conv \<^ctyp>\<open>int\<close>;
val mk_int_number = Numeral_Conv.mk_neg_number \<^ctyp>\<open>int\<close>;

(* numerals in the normal form of Numeral_Conv: 0, 1, numeral n, - 1 and - numeral n *)
fun is_normal_number t =
  (case t of
    \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => true
  | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.One\<close>\<close>\<close> => false
  | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> => true
  | \<^Const_>\<open>zero_class.zero _\<close> => true
  | \<^Const_>\<open>one_class.one _\<close> => true
  | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.One\<close>\<close> => false
  | \<^Const_>\<open>numeral _ for _\<close> => true
  | _ => false);

fun ground_atom_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>less \<^Type>\<open>int\<close> for m n\<close> =>
      if is_normal_number m andalso is_normal_number n then
        let val (cm, cn) = Thm.dest_binop ct in int_less_conv cm cn end
      else
        eval_simp_conv ctxt ct
  | \<^Const_>\<open>less_eq \<^Type>\<open>int\<close> for m n\<close> =>
      if is_normal_number m andalso is_normal_number n then
        let val (cm, cn) = Thm.dest_binop ct in int_le_conv cm cn end
      else
        eval_simp_conv ctxt ct
  | \<^Const_>\<open>HOL.eq \<^Type>\<open>int\<close> for m n\<close> =>
      if is_normal_number m andalso is_normal_number n then
        let val (cm, cn) = Thm.dest_binop ct in int_eq_conv cm cn end
      else
        eval_simp_conv ctxt ct
  | \<^Const_>\<open>dvd \<^Type>\<open>int\<close> for d n\<close> =>
      if is_normal_number d andalso is_normal_number n andalso dest_number d > 0 then
        let val (cd, cn) = Thm.dest_binop ct in int_dvd_conv cd cn end
      else
        eval_simp_conv ctxt ct
  | _ => eval_simp_conv ctxt ct);

(* d dvd t == False for a linear term t in normal form, e.g. 4 dvd 2 * x + 1, if the gcd g of d and
   the coefficients of t does not divide the constant k of t: d dvd t implies g dvd t, which is
   equivalent to g dvd k; likewise 0 = t == False and c * x = t == False for the equations in the
   normal form of lin, e.g. 0 = 2 * x + 1, with the gcd g of c and the coefficients of t *)

local

(* the gcd of g and the coefficients of a linear term in normal form, and its constant *)
fun coeff_gcd g \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c _\<close> r\<close> =
      if is_normal_number c then coeff_gcd (Integer.gcd g (dest_number c)) r else NONE
  | coeff_gcd g k = if is_normal_number k then SOME (g, dest_number k) else NONE;

(* th: g dvd t0 == g dvd t, where g divides the coefficients of t0 before t; extended to
   g dvd t0 == False, since g does not divide the constant; tail-recursive *)
fun dvd_constant cg th =
  let val ct = Thm.dest_arg (Thm.rhs_of th) in
    (case Thm.term_of ct of
      \<^Const_>\<open>plus _ for _ _\<close> =>
        let
          val (ccx, cr) = Thm.dest_binop ct;
          val (cc, cx) = Thm.dest_binop ccx;
          val th' =
            Thm.implies_elim
              \<^instantiate>\<open>g = cg and c = cc and x = cx and r = cr in
                lemma \<open>(g dvd c) \<equiv> True \<Longrightarrow> (g dvd c * x + r) \<equiv> (g dvd r)\<close>
                  for g c x r :: int
                by (unfold atomize_eq) (simp add: dvd_add_right_iff dvd_mult2)\<close>
              (int_dvd_conv cg cc);
        in dvd_constant cg (Thm.transitive th th') end
    | _ => Thm.transitive th (int_dvd_conv cg ct))
  end;

in

fun gcd_false ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>dvd \<^Type>\<open>int\<close> for d t\<close> =>
      if is_normal_number d andalso dest_number d > 1 then
        (case coeff_gcd (dest_number d) t of
          SOME (g, k) =>
            if g > 1 andalso k mod g <> 0 then
              let
                val (cd, ct') = Thm.dest_binop ct;
                val cg = Numeral.mk_cnumber \<^ctyp>\<open>int\<close> g;
                val cgt = \<^instantiate>\<open>g = cg and t = ct' in cterm \<open>g dvd t\<close> for g t :: int\<close>;
              in
                SOME
                  (Thm.implies_elim
                    (Thm.implies_elim
                      \<^instantiate>\<open>g = cg and d = cd and t = ct' in
                        lemma \<open>(g dvd d) \<equiv> True \<Longrightarrow> (g dvd t) \<equiv> False \<Longrightarrow> (d dvd t) \<equiv> False\<close>
                          for g d t :: int
                        by (unfold atomize_eq) (auto dest: dvd_trans)\<close>
                      (int_dvd_conv cg cd))
                    (dvd_constant cg (Thm.reflexive cgt)))
              end
            else
              NONE
        | NONE => NONE)
      else
        NONE
  | \<^Const_>\<open>HOL.eq \<^Type>\<open>int\<close> for \<^Const_>\<open>zero_class.zero _\<close> t\<close> =>
      (case coeff_gcd 0 t of
        SOME (g, k) =>
          if g > 1 andalso k mod g <> 0 then
            let
              val ct' = Thm.dest_arg ct;
              val cg = Numeral.mk_cnumber \<^ctyp>\<open>int\<close> g;
              val cgt = \<^instantiate>\<open>g = cg and t = ct' in cterm \<open>g dvd t\<close> for g t :: int\<close>;
            in
              SOME
                (Thm.implies_elim
                  \<^instantiate>\<open>g = cg and t = ct' in
                    lemma \<open>(g dvd t) \<equiv> False \<Longrightarrow> (0 = t) \<equiv> False\<close> for g t :: int
                    by (unfold atomize_eq) auto\<close>
                  (dvd_constant cg (Thm.reflexive cgt)))
            end
          else
            NONE
      | NONE => NONE)
  | \<^Const_>\<open>HOL.eq \<^Type>\<open>int\<close> for \<^Const_>\<open>times _ for c _\<close> t\<close> =>
      if is_normal_number c then
        (case coeff_gcd (dest_number c) t of
          SOME (g, k) =>
            if g > 1 andalso k mod g <> 0 then
              let
                val (ccx, ct') = Thm.dest_binop ct;
                val (cc, cx) = Thm.dest_binop ccx;
                val cg = Numeral.mk_cnumber \<^ctyp>\<open>int\<close> g;
                val cgt = \<^instantiate>\<open>g = cg and t = ct' in cterm \<open>g dvd t\<close> for g t :: int\<close>;
              in
                SOME
                  (Thm.implies_elim
                    (Thm.implies_elim
                      \<^instantiate>\<open>g = cg and c = cc and x = cx and t = ct' in
                        lemma \<open>(g dvd c) \<equiv> True \<Longrightarrow> (g dvd t) \<equiv> False \<Longrightarrow> (c * x = t) \<equiv> False\<close>
                          for g c x t :: int
                        by (unfold atomize_eq) (auto dest: dvd_mult2)\<close>
                      (int_dvd_conv cg cc))
                    (dvd_constant cg (Thm.reflexive cgt)))
              end
            else
              NONE
        | NONE => NONE)
      else
        NONE
  | _ => NONE);

end;

(* A == A' for a formula A: if A is a conjunction, disjunction or negation with True or False as an
   operand, A' is A simplified at the top by instantiating the matching lemma, in constant time
   unlike Conv.rewrs_conv; otherwise A' = A *)
fun bool_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for \<^Const_>\<open>True\<close> _\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(True \<and> P) \<equiv> P\<close> by simp\<close>
  | \<^Const_>\<open>HOL.conj for \<^Const_>\<open>False\<close> _\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(False \<and> P) \<equiv> False\<close> by simp\<close>
  | \<^Const_>\<open>HOL.conj for _ \<^Const_>\<open>True\<close>\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<and> True) \<equiv> P\<close> by simp\<close>
  | \<^Const_>\<open>HOL.conj for _ \<^Const_>\<open>False\<close>\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<and> False) \<equiv> False\<close> by simp\<close>
  | \<^Const_>\<open>HOL.disj for \<^Const_>\<open>True\<close> _\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(True \<or> P) \<equiv> True\<close> by simp\<close>
  | \<^Const_>\<open>HOL.disj for \<^Const_>\<open>False\<close> _\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(False \<or> P) \<equiv> P\<close> by simp\<close>
  | \<^Const_>\<open>HOL.disj for _ \<^Const_>\<open>True\<close>\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<or> True) \<equiv> True\<close> by simp\<close>
  | \<^Const_>\<open>HOL.disj for _ \<^Const_>\<open>False\<close>\<close> =>
      \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<or> False) \<equiv> P\<close> by simp\<close>
  | \<^Const_>\<open>Not for \<^Const_>\<open>True\<close>\<close> => @{lemma \<open>(\<not> True) \<equiv> False\<close> by simp}
  | \<^Const_>\<open>Not for \<^Const_>\<open>False\<close>\<close> => @{lemma \<open>(\<not> False) \<equiv> True\<close> by simp}
  | _ => Thm.reflexive ct);

local

val int_plus1_conv = Numeral_Conv.plus1_conv \<^ctyp>\<open>int\<close>;

fun is_nonneg_number t = (case perhaps_number t of SOME n => n >= 0 | NONE => false);

(* t == t' for a linear term t of an instance of a body normalized by linearize_conv, with the
   bound variable ordered last and replaced by the number i: t' is t with its constant part
   c * i + k evaluated to a numeral, which is all that needs to be evaluated in the linear terms of
   the instances; the coefficient c is 1 or - 1, since the coefficients of the eliminated variable
   are 1 after unify *)

fun numeral_tail_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c v\<close> k\<close> =>
      if not (is_number v) then
        Conv.arg_conv (numeral_tail_conv ctxt) ct
      else if not (is_normal_number v andalso is_normal_number k) then
        eval_simp_conv ctxt ct
      else
        let
          val (cci, ck) = Thm.dest_binop ct;
          val ci = Thm.dest_arg cci;
        in
          (case c of
            \<^Const_>\<open>one_class.one _\<close> =>
              let
                val th = \<^instantiate>\<open>i = ci and k = ck in
                  lemma \<open>1 * i + k \<equiv> i + k\<close> for i k :: int by simp\<close>;
              in Thm.transitive th (int_plus_conv ci ck) end
          | \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> =>
              let
                val th = \<^instantiate>\<open>i = ci and k = ck in
                  lemma \<open>- 1 * i + k \<equiv> - i + k\<close> for i k :: int by simp\<close>;
              in Thm.transitive th (int_plus_conv (Thm.dest_arg1 (Thm.rhs_of th)) ck) end
          | _ => eval_simp_conv ctxt ct)
        end
  | _ => Conv.all_conv ct);

fun inst_atom_conv ctxt ct =
  let
    val th =
      (case Thm.term_of ct of
        _ $ _ $ _ => Conv.binop_conv (numeral_tail_conv ctxt) ct
      | _ => Thm.reflexive ct);
    val rhs = Thm.rhs_of th;
  in
    if Term.exists_subterm is_Free (Thm.term_of rhs) then
      (case gcd_false rhs of
        SOME th' => Thm.transitive th th'
      | NONE => th)
    else
      Thm.transitive th (ground_atom_conv ctxt rhs)
  end;

(* A == A' for an instance A of a body normalized by linearize_conv (see numeral_tail_conv): A' is
   A with its linear terms evaluated, its ground atoms and the atoms that gcd_false refutes decided,
   and True and False simplified; the second operand of a conjunction or disjunction is evaluated
   only if the first one does not determine its value already *)
fun inst_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for _ _\<close> => inst_binop_conv ctxt \<^Const>\<open>False\<close> ct
  | \<^Const_>\<open>HOL.disj for _ _\<close> => inst_binop_conv ctxt \<^Const>\<open>True\<close> ct
  | \<^Const_>\<open>Not for _\<close> => (Conv.arg_conv (inst_conv ctxt) then_conv bool_conv) ct
  | \<^Const_>\<open>True\<close> => Thm.reflexive ct
  | \<^Const_>\<open>False\<close> => Thm.reflexive ct
  | _ => inst_atom_conv ctxt ct)

and inst_binop_conv ctxt absorb ct =
  let
    val th = Conv.arg1_conv (inst_conv ctxt) ct;
    val rhs = Thm.rhs_of th;
  in
    if Thm.term_of (Thm.dest_arg1 rhs) aconv absorb then
      Thm.transitive th (bool_conv rhs)
    else
      Thm.transitive th ((Conv.arg_conv (inst_conv ctxt) then_conv bool_conv) rhs)
  end;

(* th: Bex B0 P == L \/ Bex B P where L (given as cL) is the disjunction of the instances of P for
   the elements of B0 before B; tail-recursive to avoid deep recursion *)
fun expand_bex_set cL cB cP th =
  (case Thm.term_of cB of
    \<^Const_>\<open>insert _ for _ _\<close> =>
      let
        val (ca, cB') = Thm.dest_binop cB;
        val th' =
          \<^instantiate>\<open>L = cL and a = ca and B = cB' and P = cP in
            lemma \<open>L \<or> Bex (insert a B) P \<equiv> (L \<or> P a) \<or> Bex B P\<close> for a :: int
            by (simp add: disj_assoc)\<close>
          |> Thm.transitive th
          |> Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv bool_conv));
        val cL' = Thm.dest_arg1 (Thm.rhs_of th');
      in expand_bex_set cL' cB' cP th' end
  | \<^Const_>\<open>bot _\<close> =>
      Thm.transitive th
        \<^instantiate>\<open>L = cL and P = cP in lemma \<open>L \<or> Bex {} P \<equiv> L\<close> for P :: \<open>int \<Rightarrow> bool\<close> by simp\<close>
  | _ => raise CTERM ("expand_bex_set", [cB]));

(* EX b:B. P b == R for a finite set B, e.g. from cpmi and cppi: R is the disjunction of the
   instances of P for the elements of B, nested to the left, and False if B is empty *)
fun bex_set_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Bex _ for _ _\<close> =>
      let
        val (cB, cP) = Thm.dest_binop ct;
        val th = \<^instantiate>\<open>A = ct in lemma \<open>A \<equiv> False \<or> A\<close> by simp\<close>;
      in expand_bex_set \<^cterm>\<open>False\<close> cB cP th end
  | _ => Thm.reflexive ct);

fun bex_false ct =
  let val cS = Thm.dest_arg1 ct in
    \<^instantiate>\<open>S = cS in
      lemma \<open>Bex S (\<lambda>_. False) \<equiv> False\<close> for S :: \<open>int set\<close> by simp\<close>
  end;

fun expand_eval_conv ctxt = eval_simp_conv ctxt then_conv expand_conv ctxt NONE

(* A == A' for a formula A: A' is A with its bounded quantifiers over integer intervals with
   numeral bounds, the lower one nonnegative, expanded into the disjunctions of their evaluated
   instances, one instance at a time, and True and False simplified; norm: optional conversion that
   normalizes the body of a bounded quantifier, given its bound variable as a free variable, such
   that inst_conv suffices to evaluate its instances, after the quantifier over B in the body was
   expanded; otherwise, each instance is evaluated with the simplifier *)
and expand_conv ctxt norm ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Bex _ for \<^Const_>\<open>atLeastAtMost \<^Type>\<open>int\<close> for i j\<close> P\<close> =>
      if is_nonneg_number i andalso is_number j then
        (case (norm, P) of
          (_, Abs (_, _, \<^Const_>\<open>False\<close>)) => bex_false ct
        | (SOME norm, Abs _) =>
            let
              fun body_conv (cJ, _) = bex_set_conv then_conv norm cJ;
              val th = Conv.arg_conv (Conv.abs_conv body_conv ctxt) ct;
            in Thm.transitive th (expand_bex ctxt (inst_conv ctxt) (Thm.rhs_of th)) end
        | _ => expand_bex ctxt (expand_eval_conv ctxt) ct)
      else Conv.all_conv ct
  | \<^Const_>\<open>HOL.conj for _ _\<close> => expand_binop_conv ctxt norm \<^Const>\<open>False\<close> ct
  | \<^Const_>\<open>HOL.disj for _ _\<close> => expand_binop_conv ctxt norm \<^Const>\<open>True\<close> ct
  | \<^Const_>\<open>Not for _\<close> => (Conv.arg_conv (expand_conv ctxt norm) then_conv bool_conv) ct
  | _ $ _ =>
      (case norm of
        SOME _ => Conv.all_conv ct
      | NONE => (Conv.comb_conv (expand_conv ctxt norm) then_conv bool_conv) ct)
  | _ => Conv.all_conv ct)

(* A == A' for a conjunction or disjunction A: A' is A with its operands expanded by expand_conv and
   True and False simplified at the top; the second operand is expanded only if the first one does
   not determine its value already, e.g. the instances for the elements of the set in the result of
   cooper_conv if one of the instances of the formula at infinity is True *)
and expand_binop_conv ctxt norm absorb ct =
  let
    val th = Conv.arg1_conv (expand_conv ctxt norm) ct;
    val rhs = Thm.rhs_of th;
  in
    if Thm.term_of (Thm.dest_arg1 rhs) aconv absorb then
      Thm.transitive th (bool_conv rhs)
    else
      Thm.transitive th ((Conv.arg_conv (expand_conv ctxt norm) then_conv bool_conv) rhs)
  end

and expand_bex ctxt inst ct =
  let
    val (cS, cP) = Thm.dest_binop ct;
    val (ci, cj) = Thm.dest_binop cS;
    val th = \<^instantiate>\<open>A = ct in lemma \<open>A \<equiv> False \<or> A\<close> by simp\<close>;
    val cL = Thm.dest_arg1 (Thm.rhs_of th);
  in expand_bex_interval ctxt inst cL ci cj cP th end

(* th: Bex {i0..j} P == L \/ Bex {i..j} P where L (given as cL) is the disjunction of the evaluated
   instances i0, ..., i - 1; tail-recursive to avoid deep recursion *)
and expand_bex_interval ctxt inst cL ci cj cP th =
  let val le = int_le_conv ci cj in
    (case Thm.term_of (Thm.rhs_of le) of
      \<^Const_>\<open>False\<close> =>
        Thm.implies_elim
          \<^instantiate>\<open>L = cL and i = ci and j = cj and P = cP in
            lemma \<open>(i \<le> j) \<equiv> False \<Longrightarrow> L \<or> Bex {i..j} P \<equiv> L\<close> for i j :: int by simp\<close>
          le
        |> Thm.transitive th
    | _ =>
        let
          val plus1 = int_plus1_conv ci;
          val ck = Thm.rhs_of plus1;
          val th' =
            Thm.implies_elim
              (Thm.implies_elim
                \<^instantiate>\<open>L = cL and i = ci and j = cj and k = ck and P = cP in
                  lemma \<open>(i \<le> j) \<equiv> True \<Longrightarrow> i + 1 \<equiv> k \<Longrightarrow>
                    L \<or> Bex {i..j} P \<equiv> (L \<or> P i) \<or> Bex {k..j} P\<close> for i j k :: int
                  by (unfold atomize_eq) (subst simp_from_to, simp add: disj_assoc)\<close>
                le)
              plus1
            |> Thm.transitive th
            |> Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv
                (Conv.arg_conv inst then_conv bool_conv)));
          val cL' = Thm.dest_arg1 (Thm.rhs_of th');
        in
          (case Thm.term_of cL' of
            \<^Const_>\<open>True\<close> => Conv.fconv_rule (Conv.arg_conv bool_conv) th'
          | _ => expand_bex_interval ctxt inst cL' ck cj cP th')
        end)
  end;

(* Normalize a disjunction such that it is nested to the right: The expansion of bounded quantifiers
   nests it to the left, and the simplifier would take quadratic time to normalize it. Moving the
   disjuncts one by one from left to right, starting with the last one, takes a linear number of
   steps; tail-recursive to avoid deep recursion. *)

(* A == l' \/ r' from th: A == l \/ r, where r' is not a disjunction *)
fun split_disj th =
  let val rhs = Thm.rhs_of th in
    (case Thm.term_of rhs of
      \<^Const_>\<open>HOL.disj for _ \<open>\<^Const_>\<open>HOL.disj for _ _\<close>\<close>\<close> =>
        let
          val (p, cqr) = Thm.dest_binop rhs;
          val (q, r) = Thm.dest_binop cqr;
        in
          split_disj (Thm.transitive th
            \<^instantiate>\<open>p and q and r in lemma \<open>p \<or> (q \<or> r) \<equiv> (p \<or> q) \<or> r\<close> by simp\<close>)
        end
    | _ => th)
  end;

(* A == R from th: A == l \/ r, where r and R are nested to the right *)
fun shift_disj th =
  let val rhs = Thm.rhs_of th in
    (case Thm.term_of rhs of
      \<^Const_>\<open>HOL.disj for \<open>\<^Const_>\<open>HOL.disj for _ q\<close>\<close> _\<close> =>
        let
          val (cpq, r) = Thm.dest_binop rhs;
          val (p, cq) = Thm.dest_binop cpq;
        in
          (case q of
            \<^Const_>\<open>HOL.disj for _ _\<close> =>
              let val (q1, q2) = Thm.dest_binop cq in
                shift_disj (Thm.transitive th
                  \<^instantiate>\<open>p and q1 and q2 and r in
                    lemma \<open>(p \<or> (q1 \<or> q2)) \<or> r \<equiv> ((p \<or> q1) \<or> q2) \<or> r\<close> by simp\<close>)
              end
          | _ =>
              shift_disj (Thm.transitive th
                \<^instantiate>\<open>p and q = cq and r in
                  lemma \<open>(p \<or> q) \<or> r \<equiv> p \<or> (q \<or> r)\<close> by simp\<close>))
        end
    | _ => th)
  end;

fun disj_assoc_conv ct = shift_disj (split_disj (Thm.reflexive ct));

fun bex_empty_false ct =
  let val cP = Thm.dest_arg ct in
    \<^instantiate>\<open>P = cP in lemma \<open>Bex {} P \<equiv> False\<close> for P :: \<open>int \<Rightarrow> bool\<close> by simp\<close>
  end;

in

(* A == A' for a disjunction A of formulas from cpmi and cppi: A' is A with its disjuncts
   EX j:{1..D}. EX b:{}. P evaluated to False and True and False simplified, right after the
   elimination, before the whole formula is normalized: the body P is not needed, and it can be
   large, e.g. the expansion of the previously eliminated quantifier; the outer quantifier is
   evaluated as well, such that its D instances False are not expanded *)
fun bex_empty_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.disj for _ _\<close> => (Conv.binop_conv (bex_empty_conv ctxt) then_conv bool_conv) ct
  | \<^Const_>\<open>Bex _ for _ \<open>Abs (_, _, \<^Const_>\<open>Bex _ for \<^Const_>\<open>bot _\<close> _\<close>)\<close>\<close> =>
      (Conv.arg_conv (Conv.abs_conv (K bex_empty_false) ctxt) then_conv bex_false) ct
  | _ => Conv.all_conv ct);

(* A == A' for a formula A, e.g. from cpmi and cppi in cooperex_conv: A' is A with its bounded
   quantifiers over integer intervals, e.g. EX j:{1..D}, expanded one instance at a time by
   expand_conv with norm, and its top-level disjunction nested to the right *)
fun eval_conv ctxt norm = expand_conv ctxt (SOME norm) then_conv disj_assoc_conv;

end;

(* A == A' for a formula A: A' is A with cv applied to each maximal subformula that is neither a
   conjunction nor a disjunction *)
fun literals_conv cv =
  let
    fun conv ct =
      (case Thm.term_of ct of
        \<^Const_>\<open>HOL.conj for _ _\<close> => Conv.binop_conv conv ct
      | \<^Const_>\<open>HOL.disj for _ _\<close> => Conv.binop_conv conv ct
      | _ => cv ct);
  in conv end;

(* recognising cterm without moving to terms *)

datatype fm = And of cterm*cterm| Or of cterm*cterm| Eq of cterm | NEq of cterm
            | Lt of cterm | Le of cterm | Gt of cterm | Ge of cterm
            | Dvd of cterm*cterm | NDvd of cterm*cterm | Nox

fun whatis x ct =
( case Thm.term_of ct of
  Const(\<^const_name>\<open>HOL.conj\<close>,_)$_$_ => And (Thm.dest_binop ct)
| Const (\<^const_name>\<open>HOL.disj\<close>,_)$_$_ => Or (Thm.dest_binop ct)
| Const (\<^const_name>\<open>HOL.eq\<close>,_)$y$_ => if Thm.term_of x aconv y then Eq (Thm.dest_arg ct) else Nox
| Const (\<^const_name>\<open>Not\<close>,_) $ (Const (\<^const_name>\<open>HOL.eq\<close>,_)$y$_) =>
  if Thm.term_of x aconv y then NEq (funpow 2 Thm.dest_arg ct) else Nox
| Const (\<^const_name>\<open>Orderings.less\<close>, _) $ y$ z =>
   if Thm.term_of x aconv y then Lt (Thm.dest_arg ct)
   else if Thm.term_of x aconv z then Gt (Thm.dest_arg1 ct) else Nox
| Const (\<^const_name>\<open>Orderings.less_eq\<close>, _) $ y $ z =>
   if Thm.term_of x aconv y then Le (Thm.dest_arg ct)
   else if Thm.term_of x aconv z then Ge (Thm.dest_arg1 ct) else Nox
| Const (\<^const_name>\<open>Rings.dvd\<close>,_)$_$(Const(\<^const_name>\<open>Groups.plus\<close>,_)$y$_) =>
   if Thm.term_of x aconv y then Dvd (Thm.dest_binop ct ||> Thm.dest_arg) else Nox
| Const (\<^const_name>\<open>Not\<close>,_) $ (Const (\<^const_name>\<open>Rings.dvd\<close>,_)$_$(Const(\<^const_name>\<open>Groups.plus\<close>,_)$y$_)) =>
   if Thm.term_of x aconv y then
   NDvd (Thm.dest_binop (Thm.dest_arg ct) ||> Thm.dest_arg) else Nox
| _ => Nox)
  handle CTERM _ => Nox;

val inst' = fn cts => Thm.instantiate' [] (map SOME cts);
val cadd =  \<^cterm>\<open>(+) :: int => _\<close>
val cmulC =  \<^cterm>\<open>(*) :: int => _\<close>
val cminus =  \<^cterm>\<open>(-) :: int => _\<close>
val cone =  \<^cterm>\<open>1 :: int\<close>
val [addC, mulC, subC] = map Thm.term_of [cadd, cmulC, cminus]
val [zero, one] = [\<^term>\<open>0 :: int\<close>, \<^term>\<open>1 :: int\<close>];

fun numeral1 f n = HOLogic.mk_number iT (f (dest_number n));
fun numeral2 f m n = HOLogic.mk_number iT (f (dest_number m) (dest_number n));

val [minus1,plus1] =
    map (fn c => fn t => Thm.apply (Thm.apply c t) cone) [cminus,cadd];

(* Proofs for Cooper's theorem, for a fixed x: The proofs for a formula p are combined from those
   for its subformulas by propositional rules. Abstracting over x only once, at the end, avoids
   traversing the subformulas at every connective, which would take quadratic time.

   With s = x - D for the -infinity version and s = x + D for the +infinity version:
     inf: x < z ==> p = p'  (or z < x ==> p = p')
     set: p --> p[s/x]  (under the hypothesis that x is not covered by the A or B set)
     period: p' == p'[s/x] *)

type pointwise = {z: cterm, inf: thm, set: thm, period: thm};

local

val x_var = (("x", 0), iT);
val D_var = (("D", 0), iT);
val S_var = (("S", 0), \<^typ>\<open>int set\<close>);
val z_var = (("z", 0), iT);
val z'_var = (("z'", 0), iT);
val t_var = (("t", 0), iT);
val d_var = (("d", 0), iT);
val P_var = (("P", 0), bT);
val P'_var = (("P'", 0), bT);
val Q_var = (("Q", 0), bT);
val Q'_var = (("Q'", 0), bT);

fun inst insts = Thm.instantiate (TVars.empty, Vars.make insts);
fun inst_t t = Thm.instantiate (TVars.empty, Vars.make1 (t_var, t));

val conj_tm = \<^cterm>\<open>HOL.conj\<close>;
val disj_tm = \<^cterm>\<open>HOL.disj\<close>;
val not_tm = \<^cterm>\<open>Not\<close>;
val min_tm = \<^cterm>\<open>min :: int \<Rightarrow> _\<close>;
val max_tm = \<^cterm>\<open>max :: int \<Rightarrow> _\<close>;
val zero_tm = \<^cterm>\<open>0 :: int\<close>;
val refl_True = Thm.reflexive true_tm;
val refl_False = Thm.reflexive false_tm;

val set_conj = @{lemma "(P \<longrightarrow> P') \<Longrightarrow> (Q \<longrightarrow> Q') \<Longrightarrow> P \<and> Q \<longrightarrow> P' \<and> Q'" by blast};
val set_disj = @{lemma "(P \<longrightarrow> P') \<Longrightarrow> (Q \<longrightarrow> Q') \<Longrightarrow> P \<or> Q \<longrightarrow> P' \<or> Q'" by blast};
val set_period = @{lemma "(P \<equiv> P') \<Longrightarrow> P \<longrightarrow> P'" by simp};

fun junct bound_tm junct_tm inf_rule set_rule (p, pw: pointwise) (q, pw': pointwise) : pointwise =
  let
    val rhs = Thm.dest_arg o Thm.dest_arg;
    val rhs_inf = rhs o #2 o Thm.dest_implies o Thm.cprop_of;
    val rhs_set = rhs o Thm.cprop_of;
  in
   {z = Thm.mk_binop bound_tm (#z pw) (#z pw'),
    inf =
      FWD (inst [(z_var, #z pw), (z'_var, #z pw'), (P_var, p), (Q_var, q),
          (P'_var, rhs_inf (#inf pw)), (Q'_var, rhs_inf (#inf pw'))] inf_rule)
        [#inf pw, #inf pw'],
    set =
      FWD (inst [(P_var, p), (Q_var, q), (P'_var, rhs_set (#set pw)), (Q'_var, rhs_set (#set pw'))]
          set_rule)
        [#set pw, #set pw'],
    period = Drule.binop_cong_rule junct_tm (#period pw) (#period pw')}
  end;

(* atoms that are the same at infinity *)
fun periodic inf_rule ct th : pointwise =
 {z = zero_tm,
  inf = inst [(P_var, ct)] inf_rule,
  set = Thm.implies_elim (inst [(P_var, ct), (P'_var, Thm.rhs_of th)] set_period) th,
  period = th};

fun pointwise bound_tm atom inf_conj inf_disj inf_P period_dvd x dvd ct =
  let
    fun dvd_period (d, t) = Thm.implies_elim (inst [(d_var, d), (t_var, t)] period_dvd) (dvd d);
    fun pw ct =
      (case whatis x ct of
        And (p, q) => junct bound_tm conj_tm inf_conj set_conj (p, pw p) (q, pw q)
      | Or (p, q) => junct bound_tm disj_tm inf_disj set_disj (p, pw p) (q, pw q)
      | Dvd dt => periodic inf_P ct (dvd_period dt)
      | NDvd dt => periodic inf_P ct (Drule.arg_cong_rule not_tm (dvd_period dt))
      | Nox => periodic inf_P ct (Thm.reflexive ct)
      | fm => atom fm);
  in pw ct end;

fun atom t inf set period : pointwise = {z = t, inf = inst_t t inf, set = set, period = period};

(* ct is EX x. p, where p is given by its abstraction P; hyp is the hypothesis for the set *)
fun cooper_thm rule hyp (x, p) D S dp ({z, inf, set, period}: pointwise) =
  let
    val p' = Thm.dest_arg (Thm.dest_arg (#2 (Thm.dest_implies (Thm.cprop_of inf))));
    fun int_pred_var a = ((a, 0), \<^typ>\<open>int \<Rightarrow> bool\<close>);
  in
    FWD
      (Thm.instantiate_beta (TVars.empty,
        Vars.make [(int_pred_var "P", Thm.lambda x p), (int_pred_var "P'", Thm.lambda x p'),
          (D_var, D), (S_var, S), (z_var, z)]) rule)
      [dp, Thm.forall_intr x inf, Thm.forall_intr x (Thm.implies_intr hyp set),
        Thm.forall_intr x period]
  end;

in

fun cooper_minf (x, p) D S dp dvd inS =
  let
    val inst_x = inst [(x_var, x), (D_var, D)];
    val hyp =
      \<^instantiate>\<open>x and D and S in cprop \<open>\<forall>j\<in>{1..D}. \<forall>b\<in>S. x \<noteq> b + j\<close> for x D :: int\<close>;
    fun set_rule th = FWD (inst [(x_var, x), (D_var, D), (S_var, S)] th) [dp, Thm.assume hyp];
    val inf_conj = inst_x @{thm minf_pointwise(1)};
    val inf_disj = inst_x @{thm minf_pointwise(2)};
    val inf_eq = inst_x @{thm minf_pointwise(3)};
    val inf_neq = inst_x @{thm minf_pointwise(4)};
    val inf_lt = inst_x @{thm minf_pointwise(5)};
    val inf_le = inst_x @{thm minf_pointwise(6)};
    val inf_gt = inst_x @{thm minf_pointwise(7)};
    val inf_ge = inst_x @{thm minf_pointwise(8)};
    val inf_P = inst_x @{thm minf_pointwise(9)};
    val set_eq = set_rule @{thm bset_pointwise(1)};
    val set_neq = set_rule @{thm bset_pointwise(2)};
    val set_lt = set_rule @{thm bset_pointwise(3)};
    val set_le = set_rule @{thm bset_pointwise(4)};
    val set_gt = set_rule @{thm bset_pointwise(5)};
    val set_ge = set_rule @{thm bset_pointwise(6)};
    fun mem th t ct = Thm.implies_elim (inst_t t th) (inS ct);
    fun at (Eq t) = atom t inf_eq (mem set_eq t (minus1 t)) refl_False
      | at (NEq t) = atom t inf_neq (mem set_neq t t) refl_True
      | at (Lt t) = atom t inf_lt (inst_t t set_lt) refl_True
      | at (Le t) = atom t inf_le (inst_t t set_le) refl_True
      | at (Gt t) = atom t inf_gt (mem set_gt t t) refl_False
      | at (Ge t) = atom t inf_ge (mem set_ge t (minus1 t)) refl_False
      | at _ = raise COOPER "cooper_minf: not an atom";
  in
    pointwise min_tm at inf_conj inf_disj inf_P (inst_x @{thm period_pointwise(1)}) x dvd p
    |> cooper_thm @{thm cpmi_pointwise} hyp (x, p) D S dp
  end;

fun cooper_pinf (x, p) D S dp dvd inS =
  let
    val inst_x = inst [(x_var, x), (D_var, D)];
    val hyp =
      \<^instantiate>\<open>x and D and S in cprop \<open>\<forall>j\<in>{1..D}. \<forall>b\<in>S. x \<noteq> b - j\<close> for x D :: int\<close>;
    fun set_rule th = FWD (inst [(x_var, x), (D_var, D), (S_var, S)] th) [dp, Thm.assume hyp];
    val inf_conj = inst_x @{thm pinf_pointwise(1)};
    val inf_disj = inst_x @{thm pinf_pointwise(2)};
    val inf_eq = inst_x @{thm pinf_pointwise(3)};
    val inf_neq = inst_x @{thm pinf_pointwise(4)};
    val inf_lt = inst_x @{thm pinf_pointwise(5)};
    val inf_le = inst_x @{thm pinf_pointwise(6)};
    val inf_gt = inst_x @{thm pinf_pointwise(7)};
    val inf_ge = inst_x @{thm pinf_pointwise(8)};
    val inf_P = inst_x @{thm pinf_pointwise(9)};
    val set_eq = set_rule @{thm aset_pointwise(1)};
    val set_neq = set_rule @{thm aset_pointwise(2)};
    val set_lt = set_rule @{thm aset_pointwise(3)};
    val set_le = set_rule @{thm aset_pointwise(4)};
    val set_gt = set_rule @{thm aset_pointwise(5)};
    val set_ge = set_rule @{thm aset_pointwise(6)};
    fun mem th t ct = Thm.implies_elim (inst_t t th) (inS ct);
    fun at (Eq t) = atom t inf_eq (mem set_eq t (plus1 t)) refl_False
      | at (NEq t) = atom t inf_neq (mem set_neq t t) refl_True
      | at (Lt t) = atom t inf_lt (mem set_lt t t) refl_False
      | at (Le t) = atom t inf_le (mem set_le t (plus1 t)) refl_False
      | at (Gt t) = atom t inf_gt (inst_t t set_gt) refl_True
      | at (Ge t) = atom t inf_ge (inst_t t set_ge) refl_True
      | at _ = raise COOPER "cooper_pinf: not an atom";
  in
    pointwise max_tm at inf_conj inf_disj inf_P (inst_x @{thm period_pointwise(2)}) x dvd p
    |> cooper_thm @{thm cppi_pointwise} hyp (x, p) D S dp
  end;

end;

    (* Canonical linear form for terms, formulae etc.. *)
fun provelin ctxt t = Goal.prove ctxt [] [] t
  (fn _ => EVERY [simp_tac (put_simpset lin_ss ctxt) 1, TRY (Lin_Arith.tac ctxt 1)]);
fun linear_cmul 0 tm = zero
  | linear_cmul n tm =
      if is_number tm then
        numeral1 (fn m => n * m) tm
      else
        (case tm of
          Const (\<^const_name>\<open>Groups.plus\<close>, _) $ a $ b =>
            addC $ linear_cmul n a $ linear_cmul n b
        | Const (\<^const_name>\<open>Groups.times\<close>, _) $ c $ x => mulC $ numeral1 (fn m => n * m) c $ x
        | Const (\<^const_name>\<open>Groups.minus\<close>, _) $ a $ b =>
            subC $ linear_cmul n a $ linear_cmul n b
        | (m as Const (\<^const_name>\<open>Groups.uminus\<close>, _)) $ a => m $ linear_cmul n a
        | _ => numeral1 (fn m => n * m) tm);
fun earlier [] x y = false
  | earlier (h::t) x y =
    if h aconv y then false else if h aconv x then true else earlier t x y;

fun linear_add vars tm1 tm2 = case (tm1, tm2) of
    (Const (\<^const_name>\<open>Groups.plus\<close>, _) $ (Const (\<^const_name>\<open>Groups.times\<close>, _) $ c1 $ x1) $ r1,
    Const (\<^const_name>\<open>Groups.plus\<close>, _) $ (Const (\<^const_name>\<open>Groups.times\<close>, _) $ c2 $ x2) $ r2) =>
   if x1 = x2 then
     let val c = numeral2 Integer.add c1 c2
      in if c = zero then linear_add vars r1 r2
         else addC$(mulC$c$x1)$(linear_add vars r1 r2)
     end
     else if earlier vars x1 x2 then addC $ (mulC $ c1 $ x1) $ linear_add vars r1 tm2
   else addC $ (mulC $ c2 $ x2) $ linear_add vars tm1 r2
 | (Const (\<^const_name>\<open>Groups.plus\<close>, _) $ (Const (\<^const_name>\<open>Groups.times\<close>, _) $ c1 $ x1) $ r1, _) =>
      addC $ (mulC $ c1 $ x1) $ linear_add vars r1 tm2
 | (_, Const (\<^const_name>\<open>Groups.plus\<close>, _) $ (Const (\<^const_name>\<open>Groups.times\<close>, _) $ c2 $ x2) $ r2) =>
      addC $ (mulC $ c2 $ x2) $ linear_add vars tm1 r2
 | (_, _) => numeral2 Integer.add tm1 tm2;

fun linear_neg tm = linear_cmul ~1 tm;
fun linear_sub vars tm1 tm2 = linear_add vars tm1 (linear_neg tm2);

fun lint vars tm =  if is_number tm then tm  else case tm of
  Const (\<^const_name>\<open>Groups.uminus\<close>, _) $ t => linear_neg (lint vars t)
| Const (\<^const_name>\<open>Groups.plus\<close>, _) $ s $ t => linear_add vars (lint vars s) (lint vars t)
| Const (\<^const_name>\<open>Groups.minus\<close>, _) $ s $ t => linear_sub vars (lint vars s) (lint vars t)
| Const (\<^const_name>\<open>Groups.times\<close>, _) $ s $ t =>
  let val s' = lint vars s
      val t' = lint vars t
  in case perhaps_number s' of SOME n => linear_cmul n t'
   | NONE => (case perhaps_number t' of SOME n => linear_cmul n s'
   | NONE => raise COOPER "lint: not linear")
  end
 | _ => addC $ (mulC $ one $ tm) $ zero;

fun lin (vs as _::_) (Const (\<^const_name>\<open>Not\<close>, _) $ (Const (\<^const_name>\<open>Orderings.less\<close>, T) $ s $ t)) =
    lin vs (Const (\<^const_name>\<open>Orderings.less_eq\<close>, T) $ t $ s)
  | lin (vs as _::_) (Const (\<^const_name>\<open>Not\<close>,_) $ (Const(\<^const_name>\<open>Orderings.less_eq\<close>, T) $ s $ t)) =
    lin vs (Const (\<^const_name>\<open>Orderings.less\<close>, T) $ t $ s)
  | lin vs (Const (\<^const_name>\<open>Not\<close>,T)$t) = Const (\<^const_name>\<open>Not\<close>,T)$ (lin vs t)
  | lin (vs as _::_) (Const(\<^const_name>\<open>Rings.dvd\<close>,_)$d$t) =
    HOLogic.mk_binrel \<^const_name>\<open>Rings.dvd\<close> (numeral1 abs d, lint vs t)
  | lin (vs as x::_) ((b as Const(\<^const_name>\<open>HOL.eq\<close>,_))$s$t) =
     (case lint vs (subC$t$s) of
      (t as _$(m$c$y)$r) =>
        if x <> y then b$zero$t
        else if dest_number c < 0 then b$(m$(numeral1 ~ c)$y)$r
        else b$(m$c$y)$(linear_neg r)
      | t => b$zero$t)
  | lin (vs as x::_) (b$s$t) =
     (case lint vs (subC$t$s) of
      (t as _$(m$c$y)$r) =>
        if x <> y then b$zero$t
        else if dest_number c < 0 then b$(m$(numeral1 ~ c)$y)$r
        else b$(linear_neg r)$(m$c$y)
      | t => b$zero$t)
  | lin vs fm = fm;

(* whether t is a variable for lint, i.e. neither a numeral nor an arithmetic operation *)
fun is_lint_atom t =
  (case t of
    \<^Const_>\<open>zero_class.zero _\<close> => false
  | \<^Const_>\<open>one_class.one _\<close> => false
  | \<^Const_>\<open>numeral _ for _\<close> => false
  | \<^Const_>\<open>uminus _ for _\<close> => false
  | \<^Const_>\<open>plus _ for _ _\<close> => false
  | \<^Const_>\<open>minus _ for _ _\<close> => false
  | \<^Const_>\<open>times _ for _ _\<close> => false
  | _ => true);

(* whether c is a positive numeral in normal form *)
fun is_pos_normal_number c =
  (case c of
    \<^Const_>\<open>one_class.one _\<close> => true
  | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.One\<close>\<close> => false
  | \<^Const_>\<open>numeral _ for _\<close> => true
  | _ => false);

(* whether lint vs t = t for a sum t: t is c * v + r with a numeral c <> 0 in normal form, a
   variable v, and r a numeral in normal form or such a sum whose variable comes later in vs *)
fun is_lint_sum vs \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c v\<close> r\<close> =
      is_normal_number c andalso not (c aconv zero) andalso is_lint_atom v andalso
        (case r of
          \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ v'\<close> _\<close> =>
            earlier vs v v' andalso is_lint_sum vs r
        | _ => is_normal_number r)
  | is_lint_sum _ _ = false;

(* whether lint vs t = t, without computing lint vs t *)
fun is_lint vs t = is_lint_sum vs t orelse is_number t;

(* whether lin vs t = t for an atom t, without computing lin vs t: the linear term is in normal
   form with numerals in normal form, and the summand with the first variable x of vs is alone on
   the side where its coefficient is positive *)
fun is_lin [] _ = true
  | is_lin (vs as x :: _) t =
      let
        fun is_lead \<^Const_>\<open>times _ for c y\<close> = y aconv x andalso is_pos_normal_number c
          | is_lead _ = false;
        fun is_rest (u as \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ y\<close> _\<close>) =
              not (y aconv x) andalso is_lint_sum vs u
          | is_rest u = is_normal_number u;
      in
        (case t of
          \<^Const_>\<open>Not for \<^Const_>\<open>less _ for _ _\<close>\<close> => false
        | \<^Const_>\<open>Not for \<^Const_>\<open>less_eq _ for _ _\<close>\<close> => false
        | \<^Const_>\<open>Not for u\<close> => is_lin vs u
        | \<^Const_>\<open>HOL.eq _ for s u\<close> => (s aconv zero orelse is_lead s) andalso is_rest u
        | _ $ s $ u =>
            (s aconv zero orelse is_lead s) andalso is_rest u orelse is_lead u andalso is_rest s
        | _ => true)
      end;

fun is_intrel_type T = T = \<^typ>\<open>int => int => bool\<close>;

fun is_intrel (b$_$_) = is_intrel_type (fastype_of b)
  | is_intrel (\<^term>\<open>Not\<close>$(b$_$_)) = is_intrel_type (fastype_of b)
  | is_intrel _ = false;

fun neg_numeral_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>uminus _ for \<^Const_>\<open>uminus _ for _\<close>\<close> =>
      let val cn = Thm.dest_arg (Thm.dest_arg ct) in
        \<^instantiate>\<open>n = cn in lemma \<open>- (- n) \<equiv> n\<close> for n :: int by simp\<close>
      end
  | \<^Const_>\<open>uminus _ for \<^Const_>\<open>zero_class.zero _\<close>\<close> => @{lemma \<open>- 0 \<equiv> (0::int)\<close> by simp}
  | _ => Thm.reflexive ct);

(* n == n' for a numeral n and its normal form n' *)
fun norm_number_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>uminus _ for _\<close> => (Conv.arg_conv norm_number_conv then_conv neg_numeral_conv) ct
  | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.One\<close>\<close> => @{lemma \<open>numeral Num.One \<equiv> (1::int)\<close> by simp}
  | _ => Thm.reflexive ct);

(* negation of a linear term in normal form, as computed by lint: - (c * v + r) == c' * v + r'
   with the numeral c' and the linear term r' in normal form; the recursion follows the summands *)
fun neg_linear_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>uminus _ for \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ _\<close> _\<close>\<close> =>
      let
        val (ccv, cr) = Thm.dest_binop (Thm.dest_arg ct);
        val (cc, cv) = Thm.dest_binop ccv;
        val th =
          \<^instantiate>\<open>c = cc and v = cv and r = cr in
            lemma \<open>- (c * v + r) \<equiv> - c * v + - r\<close> for c v r :: int by simp\<close>;
      in
        Thm.transitive th
          ((Conv.arg1_conv (Conv.arg1_conv neg_numeral_conv) then_conv
            Conv.arg_conv neg_linear_conv) (Thm.rhs_of th))
      end
  | _ => neg_numeral_conv ct);

(* SOME (~ A == t') for an order atom A in normal form and the normal form t' = lin vs (~ A), with
   dedicated lemmas; NONE if they do not yield t' *)

fun negated_atom_conv vs ct =
  let
    fun check th = if is_lin vs (Thm.term_of (Thm.rhs_of th)) then SOME th else NONE;
    fun is_zero cs = (case Thm.term_of cs of \<^Const_>\<open>zero_class.zero _\<close> => true | _ => false);
    fun neg_rhs th = Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv neg_linear_conv)) th;
  in
    (case Thm.term_of ct of
      \<^Const_>\<open>Not for \<^Const_>\<open>less \<^Type>\<open>int\<close> for _ _\<close>\<close> =>
        let val (cs, cu) = Thm.dest_binop (Thm.dest_arg ct) in
          if is_zero cs then
            check (neg_rhs
              \<^instantiate>\<open>u = cu in
                lemma \<open>\<not> 0 < u \<equiv> 0 \<le> - u\<close> for u :: int by (unfold atomize_eq) auto\<close>)
          else
            check
              \<^instantiate>\<open>s = cs and u = cu in
                lemma \<open>\<not> s < u \<equiv> u \<le> s\<close> for s u :: int by (unfold atomize_eq) auto\<close>
        end
    | \<^Const_>\<open>Not for \<^Const_>\<open>less_eq \<^Type>\<open>int\<close> for _ _\<close>\<close> =>
        let val (cs, cu) = Thm.dest_binop (Thm.dest_arg ct) in
          if is_zero cs then
            check (neg_rhs
              \<^instantiate>\<open>u = cu in
                lemma \<open>\<not> 0 \<le> u \<equiv> 0 < - u\<close> for u :: int by (unfold atomize_eq) auto\<close>)
          else
            check
              \<^instantiate>\<open>s = cs and u = cu in
                lemma \<open>\<not> s \<le> u \<equiv> u < s\<close> for s u :: int by (unfold atomize_eq) auto\<close>
        end
    | _ => NONE)
  end;

(* g * L' == L for a numeral g and a linear term L' in normal form; the recursion follows the
   summands of L' *)
fun mult_lin_conv cg cL' =
  (case Thm.term_of cL' of
    \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ _\<close> _\<close> =>
      let
        val (ccv, cr) = Thm.dest_binop cL';
        val (cc, cv) = Thm.dest_binop ccv;
        val th1 = int_times_conv cg cc;
        val th2 = mult_lin_conv cg cr;
        val cc' = Thm.rhs_of th1;
        val cr' = Thm.rhs_of th2;
      in
        Thm.implies_elim (Thm.implies_elim
          \<^instantiate>\<open>g = cg and c = cc and v = cv and r = cr and c' = cc' and r' = cr' in
            lemma \<open>g * c \<equiv> c' \<Longrightarrow> g * r \<equiv> r' \<Longrightarrow> g * (c * v + r) \<equiv> c' * v + r'\<close>
              for g c v r c' r' :: int by (simp only: distrib_left mult.assoc [symmetric])\<close>
          th1) th2
      end
  | \<^Const_>\<open>times _ for _ _\<close> =>
      let
        val (cc, cv) = Thm.dest_binop cL';
        val th = int_times_conv cg cc;
        val cc' = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>g = cg and c = cc and v = cv and c' = cc' in
            lemma \<open>g * c \<equiv> c' \<Longrightarrow> g * (c * v) \<equiv> c' * v\<close> for g c v c' :: int
              by (simp only: mult.assoc [symmetric])\<close>
          th
      end
  | _ => int_times_conv cg cL');

(* g * L' + e == L for numerals g and e and a linear term L' in normal form; the recursion follows
   the summands of L' *)
fun mult_add_lin_conv cg ce cL' =
  (case Thm.term_of cL' of
    \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ _\<close> _\<close> =>
      let
        val (ccv, cr) = Thm.dest_binop cL';
        val (cc, cv) = Thm.dest_binop ccv;
        val th1 = int_times_conv cg cc;
        val th2 = mult_add_lin_conv cg ce cr;
        val cc' = Thm.rhs_of th1;
        val cr' = Thm.rhs_of th2;
      in
        Thm.implies_elim (Thm.implies_elim
          \<^instantiate>\<open>g = cg and c = cc and v = cv and r = cr and e = ce and c' = cc' and r' = cr' in
            lemma \<open>g * c \<equiv> c' \<Longrightarrow> g * r + e \<equiv> r' \<Longrightarrow> g * (c * v + r) + e \<equiv> c' * v + r'\<close>
              for g c v r e c' r' :: int
              by (simp only: distrib_left mult.assoc [symmetric] add.assoc)\<close>
          th1) th2
      end
  | _ =>
      let
        val th = int_times_conv cg cL';
        val th' = Thm.combination (Thm.combination (Thm.reflexive \<^cterm>\<open>(+) :: int \<Rightarrow> _\<close>) th)
          (Thm.reflexive ce);
      in Thm.transitive th' (int_plus_conv (Thm.rhs_of th) ce) end);

(* linear terms and atoms in normal form with dedicated proofs: t == lint vs t and t == lin vs t;
   the recursion follows the structure of t and the summands of the normal forms *)

(* L1 + L2 == L for linear terms L1 and L2 in normal form, with L as computed by linear_add *)
fun add_lin_conv vs cL1 cL2 =
  (case (Thm.term_of cL1, Thm.term_of cL2) of
    (\<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ v1\<close> _\<close>,
     \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ v2\<close> _\<close>) =>
      if v1 = v2 then
        add_same_conv vs cL1 cL2
      else if earlier vs v1 v2 then
        add_left_conv vs cL1 cL2
      else
        add_right_conv vs cL1 cL2
  | (\<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ _\<close> _\<close>, _) => add_left_conv vs cL1 cL2
  | (_, \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for _ _\<close> _\<close>) => add_right_conv vs cL1 cL2
  | _ => int_plus_conv cL1 cL2)
and add_same_conv vs cL1 cL2 =
  let
    val (ccv1, cr1) = Thm.dest_binop cL1;
    val (cc1, cv) = Thm.dest_binop ccv1;
    val (ccv2, cr2) = Thm.dest_binop cL2;
    val cc2 = Thm.dest_arg1 ccv2;
    val th1 = int_plus_conv cc1 cc2;
    val th2 = add_lin_conv vs cr1 cr2;
    val cc = Thm.rhs_of th1;
    val cr = Thm.rhs_of th2;
  in
    if Thm.term_of cc aconv zero then
      Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>c1 = cc1 and c2 = cc2 and v = cv and r1 = cr1 and r2 = cr2 and r = cr in
          lemma \<open>c1 + c2 \<equiv> 0 \<Longrightarrow> r1 + r2 \<equiv> r \<Longrightarrow> c1 * v + r1 + (c2 * v + r2) \<equiv> r\<close>
            for c1 c2 v r1 r2 r :: int
            by (unfold atomize_eq)
              (metis add.assoc add.left_commute distrib_right mult_zero_left add_0)\<close>
        th1) th2
    else
      Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>c1 = cc1 and c2 = cc2 and v = cv and r1 = cr1 and r2 = cr2 and c = cc and
            r = cr in
          lemma \<open>c1 + c2 \<equiv> c \<Longrightarrow> r1 + r2 \<equiv> r \<Longrightarrow> c1 * v + r1 + (c2 * v + r2) \<equiv> c * v + r\<close>
            for c1 c2 c v r1 r2 r :: int
            by (unfold atomize_eq) (metis add.assoc add.left_commute distrib_right)\<close>
        th1) th2
  end
and add_left_conv vs cL1 cL2 =
  let
    val (ccv, cr1) = Thm.dest_binop cL1;
    val th = add_lin_conv vs cr1 cL2;
    val cr = Thm.rhs_of th;
  in
    Thm.implies_elim
      \<^instantiate>\<open>cv = ccv and r1 = cr1 and l2 = cL2 and r = cr in
        lemma \<open>r1 + l2 \<equiv> r \<Longrightarrow> cv + r1 + l2 \<equiv> cv + r\<close> for cv r1 l2 r :: int
          by (simp only: add.assoc)\<close>
      th
  end
and add_right_conv vs cL1 cL2 =
  let
    val (ccv, cr2) = Thm.dest_binop cL2;
    val th = add_lin_conv vs cL1 cr2;
    val cr = Thm.rhs_of th;
  in
    Thm.implies_elim
      \<^instantiate>\<open>cv = ccv and l1 = cL1 and r2 = cr2 and r = cr in
        lemma \<open>l1 + r2 \<equiv> r \<Longrightarrow> l1 + (cv + r2) \<equiv> cv + r\<close> for cv l1 r2 r :: int
          by (simp only: add.left_commute [of l1])\<close>
      th
  end;

(* n * L == L' for a numeral n in normal form and a linear term L in normal form, with L' as
   computed by linear_cmul *)
fun cmul_lin_conv cn cL =
  (case Thm.term_of cn of
    \<^Const_>\<open>zero_class.zero _\<close> =>
      \<^instantiate>\<open>a = cL in lemma \<open>0 * a \<equiv> 0\<close> for a :: int by simp\<close>
  | _ => mult_lin_conv cn cL);

(* t == lint vs t, except that numerals are put into normal form also when t is a numeral *)
fun lin_term_conv vs ct =
  let val t = Thm.term_of ct in
    if is_normal_number t then
      Thm.reflexive ct
    else if is_number t then
      norm_number_conv ct
    else
      (case t of
        \<^Const_>\<open>uminus _ for _\<close> => (Conv.arg_conv (lin_term_conv vs) then_conv neg_linear_conv) ct
      | \<^Const_>\<open>plus _ for _ _\<close> =>
          let
            val th = Conv.binop_conv (lin_term_conv vs) ct;
            val (cL1, cL2) = Thm.dest_binop (Thm.rhs_of th);
          in Thm.transitive th (add_lin_conv vs cL1 cL2) end
      | \<^Const_>\<open>minus _ for _ _\<close> =>
          let
            val (cs, ct') = Thm.dest_binop ct;
            val th =
              \<^instantiate>\<open>s = cs and t = ct' in lemma \<open>s - t \<equiv> s + - t\<close> for s t :: int by simp\<close>;
          in Thm.transitive th (lin_term_conv vs (Thm.rhs_of th)) end
      | \<^Const_>\<open>times _ for _ _\<close> =>
          let
            val th = Conv.binop_conv (lin_term_conv vs) ct;
            val (cs, ct') = Thm.dest_binop (Thm.rhs_of th);
          in
            if is_number (Thm.term_of cs) then
              Thm.transitive th (cmul_lin_conv cs ct')
            else if is_number (Thm.term_of ct') then
              let
                val th' =
                  \<^instantiate>\<open>a = cs and b = ct' in
                    lemma \<open>a * b \<equiv> b * a\<close> for a b :: int by (simp only: mult.commute)\<close>;
              in Thm.transitive (Thm.transitive th th') (cmul_lin_conv ct' cs) end
            else
              raise COOPER "lint: not linear"
          end
      | _ => \<^instantiate>\<open>v = ct in lemma \<open>v \<equiv> 1 * v + 0\<close> for v :: int by simp\<close>)
  end;

fun lint_conv vs ct =
  if is_lint vs (Thm.term_of ct) then
    Thm.reflexive ct
  else
    lin_term_conv vs ct;

(* 0 REL c * v + r == c' * v REL' r' with c' > 0, for c < 0 and c > 0 respectively *)

fun neg_coeff th =
  Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv (Conv.arg1_conv neg_numeral_conv))) th;

fun eq_neg_lemma cc cv cr =
  neg_coeff \<^instantiate>\<open>c = cc and v = cv and r = cr in
    lemma \<open>0 = c * v + r \<equiv> - c * v = r\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

fun eq_pos_lemma cc cv cr =
  Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv neg_linear_conv))
    \<^instantiate>\<open>c = cc and v = cv and r = cr in
      lemma \<open>0 = c * v + r \<equiv> c * v = - r\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

fun less_neg_lemma cc cv cr =
  neg_coeff \<^instantiate>\<open>c = cc and v = cv and r = cr in
    lemma \<open>0 < c * v + r \<equiv> - c * v < r\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

fun less_pos_lemma cc cv cr =
  Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv neg_linear_conv))
    \<^instantiate>\<open>c = cc and v = cv and r = cr in
      lemma \<open>0 < c * v + r \<equiv> - r < c * v\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

fun le_neg_lemma cc cv cr =
  neg_coeff \<^instantiate>\<open>c = cc and v = cv and r = cr in
    lemma \<open>0 \<le> c * v + r \<equiv> - c * v \<le> r\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

fun le_pos_lemma cc cv cr =
  Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv neg_linear_conv))
    \<^instantiate>\<open>c = cc and v = cv and r = cr in
      lemma \<open>0 \<le> c * v + r \<equiv> - r \<le> c * v\<close> for c v r :: int by (unfold atomize_eq) auto\<close>;

(* t == lin vs t for an atom t: the linear term t - s of s REL t is normalized, and if its leading
   variable is the first one x of vs, the summand with x is put on the side where its coefficient
   is positive *)
fun lin_atom_conv ctxt [] ct = Thm.reflexive ct
  | lin_atom_conv ctxt (vs as x :: _) ct =
      let
        (* th: ct == (s REL t == 0 REL t - s) *)
        fun lead neg_lemma pos_lemma th =
          let
            val th' = Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv (lin_term_conv vs))) th;
            val cL = Thm.dest_arg (Thm.rhs_of th');
          in
            (case Thm.term_of cL of
              \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c y\<close> _\<close> =>
                if x <> y then
                  th'
                else
                  let
                    val (ccv, cr) = Thm.dest_binop cL;
                    val (cc, cv) = Thm.dest_binop ccv;
                  in
                    if dest_number c < 0 then
                      Thm.transitive th' (neg_lemma cc cv cr)
                    else
                      Thm.transitive th' (pos_lemma cc cv cr)
                  end
            | _ => th')
          end;
      in
        (case Thm.term_of ct of
          \<^Const_>\<open>Not for \<^Const_>\<open>less \<^Type>\<open>int\<close> for _ _\<close>\<close> =>
            let
              val (cs, ct') = Thm.dest_binop (Thm.dest_arg ct);
              val th =
                \<^instantiate>\<open>s = cs and t = ct' in
                  lemma \<open>\<not> s < t \<equiv> t \<le> s\<close> for s t :: int by (unfold atomize_eq) auto\<close>;
            in Thm.transitive th (lin_atom_conv ctxt vs (Thm.rhs_of th)) end
        | \<^Const_>\<open>Not for \<^Const_>\<open>less_eq \<^Type>\<open>int\<close> for _ _\<close>\<close> =>
            let
              val (cs, ct') = Thm.dest_binop (Thm.dest_arg ct);
              val th =
                \<^instantiate>\<open>s = cs and t = ct' in
                  lemma \<open>\<not> s \<le> t \<equiv> t < s\<close> for s t :: int by (unfold atomize_eq) auto\<close>;
            in Thm.transitive th (lin_atom_conv ctxt vs (Thm.rhs_of th)) end
        | \<^Const_>\<open>Not for _\<close> => Conv.arg_conv (lin_atom_conv ctxt vs) ct
        | \<^Const_>\<open>HOL.eq \<^Type>\<open>int\<close> for _ _\<close> =>
            let val (cs, ct') = Thm.dest_binop ct in
              lead eq_neg_lemma eq_pos_lemma
                \<^instantiate>\<open>s = cs and t = ct' in
                  lemma \<open>s = t \<equiv> 0 = t - s\<close> for s t :: int by (unfold atomize_eq) auto\<close>
            end
        | \<^Const_>\<open>less \<^Type>\<open>int\<close> for _ _\<close> =>
            let val (cs, ct') = Thm.dest_binop ct in
              lead less_neg_lemma less_pos_lemma
                \<^instantiate>\<open>s = cs and t = ct' in
                  lemma \<open>s < t \<equiv> 0 < t - s\<close> for s t :: int by (unfold atomize_eq) auto\<close>
            end
        | \<^Const_>\<open>less_eq \<^Type>\<open>int\<close> for _ _\<close> =>
            let val (cs, ct') = Thm.dest_binop ct in
              lead le_neg_lemma le_pos_lemma
                \<^instantiate>\<open>s = cs and t = ct' in
                  lemma \<open>s \<le> t \<equiv> 0 \<le> t - s\<close> for s t :: int by (unfold atomize_eq) auto\<close>
            end
        | t =>
            let
              val th = provelin ctxt (HOLogic.mk_Trueprop (HOLogic.mk_eq (t, lin vs t)));
              val cB = Thm.dest_arg (Thm.dest_arg (Thm.cprop_of th));
            in
              Thm.implies_elim
                \<^instantiate>\<open>A = ct and B = cB in
                  lemma \<open>A = B \<Longrightarrow> A \<equiv> B\<close> for A B :: bool by (rule eq_reflection)\<close>
                th
            end)
      end;

fun cancel_lemma c ck ca cb =
  if c = \<^const_name>\<open>Orderings.less\<close> then
    \<^instantiate>\<open>k = ck and a = ca and b = cb in
      lemma \<open>numeral k * a < numeral k * b \<equiv> a < b\<close> for a b :: int
        by (unfold atomize_eq) (rule mult_less_cancel_left_pos, simp)\<close>
  else if c = \<^const_name>\<open>Orderings.less_eq\<close> then
    \<^instantiate>\<open>k = ck and a = ca and b = cb in
      lemma \<open>numeral k * a \<le> numeral k * b \<equiv> a \<le> b\<close> for a b :: int
        by (unfold atomize_eq) (rule mult_le_cancel_left_pos, simp)\<close>
  else if c = \<^const_name>\<open>HOL.eq\<close> then
    \<^instantiate>\<open>k = ck and a = ca and b = cb in
      lemma \<open>numeral k * a = numeral k * b \<equiv> a = b\<close> for a b :: int
        by (unfold atomize_eq) simp\<close>
  else
    \<^instantiate>\<open>k = ck and a = ca and b = cb in
      lemma \<open>numeral k * a dvd numeral k * b \<equiv> a dvd b\<close> for a b :: int
        by (unfold atomize_eq) (rule dvd_times_left_cancel_iff, simp)\<close>;

(* common factors of linear atoms in normal form, as computed by lin: if all numerals of an atom
   share a factor g > 1, they are divided by g, such that the coefficients passed on to the next
   quantifier stay small; for an inequality, it suffices that all coefficients share the factor g,
   e.g. 2 * x < 2 * y + 3 == x < y + 2: the constant is rounded, as X < Y == X' < Y' for
   X = g * X' and Y = g * Y' + e with - g < e <= 0 (likewise for <= and for the left side) *)

local

(* the gcd of g and the numerals of a linear term in normal form *)
fun lin_gcd 1 _ = 1
  | lin_gcd g \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c _\<close> r\<close> =
      lin_gcd (Integer.gcd g (dest_number c)) r
  | lin_gcd g \<^Const_>\<open>times _ for c _\<close> = Integer.gcd g (dest_number c)
  | lin_gcd g t = Integer.gcd g (dest_number t);

fun lin_div g \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c v\<close> r\<close> =
      addC $ (mulC $ HOLogic.mk_number iT (dest_number c div g) $ v) $ lin_div g r
  | lin_div g \<^Const_>\<open>times _ for c v\<close> = mulC $ HOLogic.mk_number iT (dest_number c div g) $ v
  | lin_div g t = HOLogic.mk_number iT (dest_number t div g);

(* the gcd of g and the coefficients of a linear term in normal form *)
fun coeff_gcd 1 _ = 1
  | coeff_gcd g \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c _\<close> r\<close> =
      coeff_gcd (Integer.gcd g (dest_number c)) r
  | coeff_gcd g \<^Const_>\<open>times _ for c _\<close> = Integer.gcd g (dest_number c)
  | coeff_gcd g _ = g;

(* the constant of a linear term in normal form *)
fun lin_const \<^Const_>\<open>plus _ for _ r\<close> = lin_const r
  | lin_const \<^Const_>\<open>times _ for _ _\<close> = 0
  | lin_const t = dest_number t;

(* the linear term L' with g * L' + e = L, for the constant q of L' *)
fun lin_quot g q \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c v\<close> r\<close> =
      addC $ (mulC $ HOLogic.mk_number iT (dest_number c div g) $ v) $ lin_quot g q r
  | lin_quot _ q _ = HOLogic.mk_number iT q;

fun has_var \<^Const_>\<open>plus _ for _ _\<close> = true
  | has_var \<^Const_>\<open>times _ for _ _\<close> = true
  | has_var _ = false;

fun cancel ctxt c g ct L1 L2 =
  let
    val ck = Thm.cterm_of ctxt (HOLogic.mk_numeral g);
    val cg = Thm.apply \<^cterm>\<open>numeral :: num \<Rightarrow> int\<close> ck;
    val ca = Thm.cterm_of ctxt (lin_div g L1);
    val cb = Thm.cterm_of ctxt (lin_div g L2);
    val th1 = Thm.symmetric (mult_lin_conv cg ca);
    val th2 = Thm.symmetric (mult_lin_conv cg cb);
    val th = Thm.combination (Thm.combination (Thm.reflexive (Thm.dest_fun2 ct)) th1) th2;
  in Thm.transitive th (cancel_lemma c ck ca cb) end;

fun nonpos_conds cg ce th =
  Thm.implies_elim
    (Thm.implies_elim th (int_le_conv ce \<^cterm>\<open>0 :: int\<close>))
    (int_less_conv (Thm.apply \<^cterm>\<open>uminus :: int \<Rightarrow> int\<close> cg) ce);

fun nonneg_conds cg ce th =
  Thm.implies_elim
    (Thm.implies_elim th (int_le_conv \<^cterm>\<open>0 :: int\<close> ce))
    (int_less_conv ce cg);

(* X REL Y == X' REL Y' for REL < or <= and linear terms X and Y in normal form such that the
   numeral g divides their coefficients and the constant of X, but not the constant k of Y:
   X = g * X', and Y' is Y divided by g with k / g rounded up for < and down for <= *)
fun tighten_right ctxt c g k ct L1 L2 =
  let
    val q = if c = \<^const_name>\<open>Orderings.less\<close> then ~ ((~ k) div g) else k div g;
    val ck = Thm.cterm_of ctxt (HOLogic.mk_numeral g);
    val cg = Thm.apply \<^cterm>\<open>numeral :: num \<Rightarrow> int\<close> ck;
    val ce = mk_int_number (k - g * q);
    val (cX, cY) = Thm.dest_binop ct;
    val cX' = Thm.cterm_of ctxt (lin_div g L1);
    val cY' = Thm.cterm_of ctxt (lin_quot g q L2);
    val th1 = mult_lin_conv cg cX';
    val th2 = mult_add_lin_conv cg ce cY';
  in
    if c = \<^const_name>\<open>Orderings.less\<close> then
      nonpos_conds cg ce (Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>n = ck and X = cX and X' = cX' and Y = cY and Y' = cY' and e = ce in
          lemma \<open>numeral n * X' \<equiv> X \<Longrightarrow> numeral n * Y' + e \<equiv> Y \<Longrightarrow> (e \<le> 0) \<equiv> True \<Longrightarrow>
            (- numeral n < e) \<equiv> True \<Longrightarrow> (X < Y) \<equiv> (X' < Y')\<close> for X X' Y Y' e :: int
          by (unfold atomize_eq, hypsubst_thin, cases "X' < Y'"; simp add: not_less;
            (drule zless_imp_add1_zle[of X' Y',
              THEN mult_left_mono[where c = "numeral n", OF _ zero_le_numeral]] |
             drule mult_left_mono[of Y' X' "numeral n", OF _ zero_le_numeral]);
            (simp only: distrib_left mult_1_right)?; linarith)\<close> th1) th2)
    else
      nonneg_conds cg ce (Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>n = ck and X = cX and X' = cX' and Y = cY and Y' = cY' and e = ce in
          lemma \<open>numeral n * X' \<equiv> X \<Longrightarrow> numeral n * Y' + e \<equiv> Y \<Longrightarrow> (0 \<le> e) \<equiv> True \<Longrightarrow>
            (e < numeral n) \<equiv> True \<Longrightarrow> (X \<le> Y) \<equiv> (X' \<le> Y')\<close> for X X' Y Y' e :: int
          by (unfold atomize_eq, hypsubst_thin, cases "X' \<le> Y'"; simp add: not_le;
            (drule mult_left_mono[of X' Y' "numeral n", OF _ zero_le_numeral] |
             drule zless_imp_add1_zle[of Y' X',
              THEN mult_left_mono[where c = "numeral n", OF _ zero_le_numeral]]);
            (simp only: distrib_left mult_1_right)?; linarith)\<close> th1) th2)
  end;

(* X REL Y == X' REL Y' for REL < or <= and linear terms X and Y in normal form such that the
   numeral g divides their coefficients and the constant of Y, but not the constant k of X:
   Y = g * Y', and X' is X divided by g with k / g rounded down for < and up for <= *)
fun tighten_left ctxt c g k ct L1 L2 =
  let
    val q = if c = \<^const_name>\<open>Orderings.less\<close> then k div g else ~ ((~ k) div g);
    val ck = Thm.cterm_of ctxt (HOLogic.mk_numeral g);
    val cg = Thm.apply \<^cterm>\<open>numeral :: num \<Rightarrow> int\<close> ck;
    val ce = mk_int_number (k - g * q);
    val (cX, cY) = Thm.dest_binop ct;
    val cX' = Thm.cterm_of ctxt (lin_quot g q L1);
    val cY' = Thm.cterm_of ctxt (lin_div g L2);
    val th1 = mult_add_lin_conv cg ce cX';
    val th2 = mult_lin_conv cg cY';
  in
    if c = \<^const_name>\<open>Orderings.less\<close> then
      nonneg_conds cg ce (Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>n = ck and X = cX and X' = cX' and Y = cY and Y' = cY' and e = ce in
          lemma \<open>numeral n * X' + e \<equiv> X \<Longrightarrow> numeral n * Y' \<equiv> Y \<Longrightarrow> (0 \<le> e) \<equiv> True \<Longrightarrow>
            (e < numeral n) \<equiv> True \<Longrightarrow> (X < Y) \<equiv> (X' < Y')\<close> for X X' Y Y' e :: int
          by (unfold atomize_eq, hypsubst_thin, cases "X' < Y'"; simp add: not_less;
            (drule zless_imp_add1_zle[of X' Y',
              THEN mult_left_mono[where c = "numeral n", OF _ zero_le_numeral]] |
             drule mult_left_mono[of Y' X' "numeral n", OF _ zero_le_numeral]);
            (simp only: distrib_left mult_1_right)?; linarith)\<close> th1) th2)
    else
      nonpos_conds cg ce (Thm.implies_elim (Thm.implies_elim
        \<^instantiate>\<open>n = ck and X = cX and X' = cX' and Y = cY and Y' = cY' and e = ce in
          lemma \<open>numeral n * X' + e \<equiv> X \<Longrightarrow> numeral n * Y' \<equiv> Y \<Longrightarrow> (e \<le> 0) \<equiv> True \<Longrightarrow>
            (- numeral n < e) \<equiv> True \<Longrightarrow> (X \<le> Y) \<equiv> (X' \<le> Y')\<close> for X X' Y Y' e :: int
          by (unfold atomize_eq, hypsubst_thin, cases "X' \<le> Y'"; simp add: not_le;
            (drule mult_left_mono[of X' Y' "numeral n", OF _ zero_le_numeral] |
             drule zless_imp_add1_zle[of Y' X',
              THEN mult_left_mono[where c = "numeral n", OF _ zero_le_numeral]]);
            (simp only: distrib_left mult_1_right)?; linarith)\<close> th1) th2)
  end;

fun cancel_rel ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Not for _\<close> =>
      Option.map (Thm.combination (Thm.reflexive (Thm.dest_fun ct)))
        (cancel_rel ctxt (Thm.dest_arg ct))
  | (r as Const (c, _)) $ L1 $ L2 =>
      if (is_intrel_type (fastype_of r) orelse c = \<^const_name>\<open>Rings.dvd\<close>) andalso
        (has_var L1 orelse has_var L2)
      then
        if c = \<^const_name>\<open>Orderings.less\<close> orelse c = \<^const_name>\<open>Orderings.less_eq\<close> then
          let val g = coeff_gcd (coeff_gcd 0 L1) L2 in
            if g <= 1 then
              NONE
            else
              let
                val k1 = lin_const L1;
                val k2 = lin_const L2;
              in
                if k1 mod g = 0 then
                  if k2 mod g = 0 then
                    SOME (cancel ctxt c g ct L1 L2)
                  else
                    SOME (tighten_right ctxt c g k2 ct L1 L2)
                else if k2 mod g = 0 then
                  SOME (tighten_left ctxt c g k1 ct L1 L2)
                else
                  NONE
              end
          end
        else
          let val g = lin_gcd (lin_gcd 0 L1) L2 in
            if g <= 1 then
              NONE
            else
              SOME (cancel ctxt c g ct L1 L2)
          end
      else
        NONE
  | _ => NONE)
  handle TERM _ => NONE;

in

fun cancel_factor ctxt th =
  (case cancel_rel ctxt (Thm.rhs_of th) of
    SOME th' => Thm.transitive th th'
  | NONE => th);

end;

(* 1 dvd t == True, e.g. after cancel_factor, such that it does not remain as a conjunct, e.g. of
   the result of subst_eq_conv *)
fun one_dvd_true th =
  (case Thm.term_of (Thm.rhs_of th) of
    \<^Const_>\<open>dvd _ for \<^Const_>\<open>one_class.one _\<close> _\<close> =>
      let val ct = Thm.dest_arg (Thm.rhs_of th) in
        Thm.transitive th
          \<^instantiate>\<open>t = ct in lemma \<open>1 dvd t \<equiv> True\<close> for t :: int by simp\<close>
      end
  | _ => th);

(* A == A'' from th: A == A' for an atom or negated atom A': A'' is A' with its atom decided if
   gcd_false refutes it; otherwise A'' = A' *)
fun gcd_false_rule th =
  (case Thm.term_of (Thm.rhs_of th) of
    \<^Const_>\<open>Not for _\<close> =>
      (case gcd_false (Thm.dest_arg (Thm.rhs_of th)) of
        SOME th' =>
          let val th'' = Thm.transitive th (Drule.arg_cong_rule \<^cterm>\<open>Not\<close> th') in
            Thm.transitive th'' (bool_conv (Thm.rhs_of th''))
          end
      | NONE => th)
  | _ =>
      (case gcd_false (Thm.rhs_of th) of
        SOME th' => Thm.transitive th th'
      | NONE => th));

(* d dvd t == d dvd t' for t = t' + d * m, where the constant of t' is the symmetric residue
   modulo d of the one of t, the summands of t whose coefficients d divides are dropped, and the
   coefficient c of the eliminated variable is replaced by its residue of the least absolute value
   that divides c, if any, e.g. 4 dvd 7 * x + 8 * y + 5 * z + 7 == 4 dvd - x + 5 * z - 1 for the
   eliminated variable x: the lcm of the coefficients of x does not grow; arbitrary residues, also
   of the other variables, could make it grow, e.g. 3 and 7 instead of 5 and 15 modulo 8 and 16 *)
local

fun sym_mod d n =
  let val r = n mod d in
    if 2 * r > d then
      r - d
    else
      r
  end;

fun coeff_mod d n =
  let
    val r = n mod d;
    val r' = r - d;
    fun divides a = a <> 0 andalso n mod a = 0;
  in
    if r = 0 then
      0
    else if 2 * r > d then
      if divides r' then r' else if divides r then r else n
    else if divides r then
      r
    else if divides r' then
      r'
    else
      n
  end;

(* t' and m for t; the recursion follows the summands of t *)
fun split_mod x d (t as \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c v\<close> r\<close>) =
      let
        val n = dest_number c;
        val n' = if v = x then coeff_mod d n else if n mod d = 0 then 0 else n;
        val (r', m) = split_mod x d r;
        val t' =
          if n' = n then
            if r' = r then t else addC $ (mulC $ c $ v) $ r'
          else if n' = 0 then
            r'
          else
            addC $ (mulC $ HOLogic.mk_number iT n' $ v) $ r';
        val m' =
          if n' = n then
            m
          else
            addC $ (mulC $ HOLogic.mk_number iT ((n - n') div d) $ v) $ m;
      in (t', m') end
  | split_mod _ d t =
      let
        val n = dest_number t;
        val n' = sym_mod d n;
      in
        if n' = n then
          (t, zero)
        else
          (HOLogic.mk_number iT n', HOLogic.mk_number iT ((n - n') div d))
      end;

in

fun dvd_mod_conv _ [] _ = NONE
  | dvd_mod_conv ctxt (vs as x :: _) ct =
      let
        val (cd, cu) = Thm.dest_binop ct;
        val d = dest_number (Thm.term_of cd);
      in
        if d <= 1 then
          NONE
        else
          let val (t', m) = split_mod x d (Thm.term_of cu) in
            if m aconv zero then
              NONE
            else
              let
                val ct' = Thm.cterm_of ctxt t';
                val th1 = mult_lin_conv cd (Thm.cterm_of ctxt m);
                val th2 = add_lin_conv vs ct' (Thm.rhs_of th1);
                val cm = Thm.dest_arg (Thm.lhs_of th1);
                val th =
                  Thm.implies_elim
                    \<^instantiate>\<open>d = cd and t = cu and t' = ct' and m = cm in
                      lemma \<open>t' + d * m \<equiv> t \<Longrightarrow> (d dvd t) \<equiv> (d dvd t')\<close> for d t t' m :: int
                        by (unfold atomize_eq, hypsubst_thin) (simp add: dvd_add_left_iff)\<close>
                    (Thm.transitive
                      (Thm.combination (Thm.reflexive (Thm.apply \<^cterm>\<open>(+) :: int \<Rightarrow> _\<close> ct')) th1)
                      th2);
              in
                if is_number t' then
                  SOME (Thm.transitive th (int_dvd_conv cd ct'))
                else
                  SOME th
              end
          end
      end;

end;

fun linearize_conv ctxt vs ct = case Thm.term_of ct of
  Const(\<^const_name>\<open>Rings.dvd\<close>,_)$_$_ =>
  let
    val th0 = Conv.binop_conv (lint_conv vs) ct
    (* the divisor in normal form, as expected by the numeral arithmetic *)
    val th =
      if is_normal_number (Thm.term_of (Thm.dest_arg1 (Thm.rhs_of th0))) then
        th0
      else
        Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv norm_number_conv)) th0
    val (d',t') = Thm.dest_binop (Thm.rhs_of th)
    val (dt',tt') = (Thm.term_of d', Thm.term_of t')
  in if is_number dt' andalso is_number tt'
     then
       Thm.transitive th
         ((Conv.arg_conv norm_number_conv then_conv ground_atom_conv ctxt) (Thm.rhs_of th))
     else if dt' aconv zero
     then
       let
         val th' =
           Thm.transitive th
             \<^instantiate>\<open>t = t' in lemma \<open>0 dvd t \<equiv> t = 0\<close> for t :: int by simp\<close>;
       in Thm.transitive th' (linearize_conv ctxt vs (Thm.rhs_of th')) end
     else
     gcd_false_rule (one_dvd_true (cancel_factor ctxt
     let
       val dth =
         case perhaps_number (Thm.term_of d') of
           SOME d => if d < 0 then
             (Conv.fconv_rule (Conv.arg_conv (Conv.arg1_conv norm_number_conv))
                              (Thm.transitive th (inst' [d',t'] dvd_uminus))
              handle TERM _ => th)
            else th
         | NONE => raise COOPER "linearize_conv: not linear"
      val rth =
        (case dvd_mod_conv ctxt vs (Thm.rhs_of dth) of
          SOME th' => Thm.transitive dth th'
        | NONE => dth)
     in
      case Thm.term_of (Thm.rhs_of rth) of
        \<^Const_>\<open>dvd _ for _ \<^Const_>\<open>plus _ for \<^Const_>\<open>times _ for c _\<close> _\<close>\<close> =>
        if dest_number c < 0 then
          let val (d'', t'') = Thm.dest_binop (Thm.rhs_of rth) in
            Conv.fconv_rule (Conv.arg_conv (Conv.arg_conv (lint_conv vs)))
              (Thm.transitive rth (inst' [d'', t''] dvd_uminus'))
          end
        else rth
      | _ => rth
     end))
  end
| Const (\<^const_name>\<open>Not\<close>,_)$(Const(\<^const_name>\<open>Rings.dvd\<close>,_)$_$_) =>
    (Conv.arg_conv (linearize_conv ctxt vs) then_conv bool_conv) ct
| t =>
  if is_intrel t then
    gcd_false_rule (cancel_factor ctxt
      (if is_lin vs t then
        Thm.reflexive ct
      else
        (case negated_atom_conv vs ct of
          SOME th => th
        | NONE => lin_atom_conv ctxt vs ct)))
  else
    Thm.reflexive ct;

val dvdc = \<^cterm>\<open>(dvd) :: int => _\<close>;

fun unify ctxt q =
 let
  val (e,(cx,p)) = q |> Thm.dest_comb ||> Thm.dest_abs_global
  val x = Thm.term_of cx
  val ins = insert (op = : int * int -> bool)
  fun h (acc,dacc) t =
   case Thm.term_of t of
    Const(s,_)$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y)$ _ =>
    if x aconv y andalso member (op =)
      [\<^const_name>\<open>HOL.eq\<close>, \<^const_name>\<open>Orderings.less\<close>, \<^const_name>\<open>Orderings.less_eq\<close>] s
    then (ins (dest_number c) acc,dacc) else (acc,dacc)
  | Const(s,_)$_$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y) =>
    if x aconv y andalso member (op =)
       [\<^const_name>\<open>Orderings.less\<close>, \<^const_name>\<open>Orderings.less_eq\<close>] s
    then (ins (dest_number c) acc, dacc) else (acc,dacc)
  | Const(\<^const_name>\<open>Rings.dvd\<close>,_)$_$(Const(\<^const_name>\<open>Groups.plus\<close>,_)$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y)$_) =>
    if x aconv y then (acc,ins (dest_number c) dacc) else (acc,dacc)
  | Const(\<^const_name>\<open>HOL.conj\<close>,_)$_$_ => h (h (acc,dacc) (Thm.dest_arg1 t)) (Thm.dest_arg t)
  | Const(\<^const_name>\<open>HOL.disj\<close>,_)$_$_ => h (h (acc,dacc) (Thm.dest_arg1 t)) (Thm.dest_arg t)
  | Const (\<^const_name>\<open>Not\<close>,_)$_ => h (acc,dacc) (Thm.dest_arg t)
  | _ => (acc, dacc)
  val (cs,ds) = h ([],[]) p
  val l = Integer.lcms (union (op =) cs ds)
  (* a REL b == k * a REL k * b for k > 0, with the products distributed over the linear terms a
     and b *)
  fun cv k ct =
    if k = 1 then
      Thm.reflexive ct
    else
      let
        val c = #1 (Term.dest_Const (Term.head_of (Thm.term_of ct)));
        val ck = Thm.cterm_of ctxt (HOLogic.mk_numeral k);
        val cg = Thm.apply \<^cterm>\<open>numeral :: num \<Rightarrow> int\<close> ck;
        val (ca, cb) = Thm.dest_binop ct;
        val th1 = Thm.symmetric (cancel_lemma c ck ca cb);
        val th2 =
          Thm.combination (Thm.combination (Thm.reflexive (Thm.dest_fun2 ct)) (mult_lin_conv cg ca))
            (mult_lin_conv cg cb);
      in Thm.transitive th1 th2 end
  fun unit_conv t =
   case Thm.term_of t of
   Const(\<^const_name>\<open>HOL.conj\<close>,_)$_$_ => Conv.binop_conv unit_conv t
  | Const(\<^const_name>\<open>HOL.disj\<close>,_)$_$_ => Conv.binop_conv unit_conv t
  | Const (\<^const_name>\<open>Not\<close>,_)$_ => Conv.arg_conv unit_conv t
  | Const(s,_)$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y)$ _ =>
    if x=y andalso member (op =)
      [\<^const_name>\<open>HOL.eq\<close>, \<^const_name>\<open>Orderings.less\<close>, \<^const_name>\<open>Orderings.less_eq\<close>] s
    then cv (l div dest_number c) t else Thm.reflexive t
  | Const(s,_)$_$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y) =>
    if x=y andalso member (op =)
      [\<^const_name>\<open>Orderings.less\<close>, \<^const_name>\<open>Orderings.less_eq\<close>] s
    then cv (l div dest_number c) t else Thm.reflexive t
  | Const(\<^const_name>\<open>Rings.dvd\<close>,_)$_$(Const(\<^const_name>\<open>Groups.plus\<close>,_)$(Const(\<^const_name>\<open>Groups.times\<close>,_)$c$y)$_) =>
    if x=y then cv (l div dest_number c) t else Thm.reflexive t
  | _ => Thm.reflexive t
  val uth = unit_conv p
  val clt =  Numeral.mk_cnumber \<^ctyp>\<open>int\<close> l
  val ltx = Thm.apply (Thm.apply cmulC clt) cx
  val th = Drule.arg_cong_rule e (Thm.abstract_rule (fst (dest_Free x )) cx uth)
  val th' = inst' [Thm.lambda ltx (Thm.rhs_of uth), clt] unity_coeff_ex
  val thf = Thm.transitive th
      (Thm.transitive (Thm.symmetric (Thm.beta_conversion true (Thm.cprop_of th' |> Thm.dest_arg1))) th')
  val (lth,rth) = Thm.dest_comb (Thm.cprop_of thf) |>> Thm.dest_arg |>> Thm.beta_conversion true
                  ||> Thm.beta_conversion true |>> Thm.symmetric
 in Thm.transitive (Thm.transitive lth thf) rth end;


val emptyIS = \<^cterm>\<open>{}::int set\<close>;
val insert_tm = \<^cterm>\<open>insert :: int => _\<close>;
fun mkISet cts = fold_rev (Thm.apply insert_tm #> Thm.apply) cts emptyIS;
val eqelem_imp_imp = @{thm eqelem_imp_iff} RS iffD1;
(* EX x. P x == P t if x = t is a conjunct of P x; NONE if there is no such conjunct *)

local

(* prj: projection from the theorem for the whole conjunction to the one for ct; it is only applied
   once an equality is found, so that the search itself does not perform any inferences *)
fun find_eq_conjunct x prj ct =
  (case whatis x ct of
    Eq t => SOME (t, prj)
  | And (p, q) =>
      let
        fun prj1 th = Thm.implies_elim
          \<^instantiate>\<open>p and q in lemma \<open>p \<and> q \<Longrightarrow> p\<close> by (rule conjunct1)\<close> (prj th);
        fun prj2 th = Thm.implies_elim
          \<^instantiate>\<open>p and q in lemma \<open>p \<and> q \<Longrightarrow> q\<close> by (rule conjunct2)\<close> (prj th);
      in
        (case find_eq_conjunct x prj1 p of
          NONE => find_eq_conjunct x prj2 q
        | res => res)
      end
  | _ => NONE);

fun subst_eq_conv ct =
  let
    val P = Thm.dest_arg ct;
    val (x, p) = Thm.dest_abs_global P;
    fun subst_eq (t, prj) =
      let val cp = HOLogic.mk_judgment p in
        Thm.implies_elim
          \<^instantiate>\<open>P and t in
            lemma \<open>(\<And>x. P x \<Longrightarrow> x = t) \<Longrightarrow> \<exists>x. P x \<equiv> P t\<close> for t :: int
            by (rule eq_reflection) blast\<close>
          (Thm.forall_intr x (Thm.implies_intr cp (prj (Thm.assume cp))))
      end;
  in Option.map subst_eq (find_eq_conjunct x I p) end;

(* P from P == True *)
fun true_elim th =
  Thm.equal_elim (Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close> (Thm.symmetric th)) @{thm TrueI};

fun cooper_conv ctxt vs ct =
let

 val (x,p) = Thm.dest_abs_global (Thm.dest_arg ct)
 val ins = insert (op aconvc)
 fun h t (bacc,aacc,dacc) =
  case (whatis x t) of
    And (p,q) => h q (h p (bacc,aacc,dacc))
  | Or (p,q) => h q  (h p (bacc,aacc,dacc))
  | Eq t => (ins (minus1 t) bacc,
             ins (plus1 t) aacc,dacc)
  | NEq t => (ins t bacc,
              ins t aacc, dacc)
  | Lt t => (bacc, ins t aacc, dacc)
  | Le t => (bacc, ins (plus1 t) aacc,dacc)
  | Gt t => (ins t bacc, aacc,dacc)
  | Ge t => (ins (minus1 t) bacc, aacc,dacc)
  | Dvd (d,_) => (bacc,aacc,insert (op =) (Thm.term_of d |> dest_number) dacc)
  | NDvd (d,_) => (bacc,aacc,insert (op =) (Thm.term_of d|> dest_number) dacc)
  | _ => (bacc, aacc, dacc)
 val (b0,a0,ds) = h p ([],[],[])
 val d = Integer.lcms ds
 val cd = Numeral.mk_cnumber \<^ctyp>\<open>int\<close> d
 fun divprop x = true_elim (int_dvd_conv (Numeral.mk_cnumber \<^ctyp>\<open>int\<close> x) cd);
 val dvd =
   let val tab = fold (fn d => Inttab.update (d, divprop d)) ds Inttab.empty in
     fn ct => the (Inttab.lookup tab (Thm.term_of ct |> dest_number))
       handle Option.Option =>
        (writeln ("dvd: Theorems-Table contains no entry for" ^
            Syntax.string_of_term ctxt (Thm.term_of ct)); raise Option.Option)
   end
 val dp = true_elim (int_less_conv \<^cterm>\<open>0::int\<close> cd);
    (* A and B set *)
   local
     val insI1 = Thm.instantiate' [SOME \<^ctyp>\<open>int\<close>] [] @{thm "insertI1"}
     val insI2 = Thm.instantiate' [SOME \<^ctyp>\<open>int\<close>] [] @{thm "insertI2"}
   in
    fun provein x S =
     case Thm.term_of S of
        Const(\<^const_name>\<open>Orderings.bot\<close>, _) => error "Unexpected error in Cooper, please email Amine Chaieb"
      | Const(\<^const_name>\<open>insert\<close>, _) $ y $ _ =>
         let val (cy,S') = Thm.dest_binop S
         in if Thm.term_of x aconv y then Thm.instantiate' [] [SOME x, SOME S'] insI1
         else Thm.implies_elim (Thm.instantiate' [] [SOME x, SOME S', SOME cy] insI2)
                           (provein x S')
         end
   end

 val al = map (lint vs o Thm.term_of) a0
 val bl = map (lint vs o Thm.term_of) b0
 val (s0, cooper) =
   if length (distinct (op aconv) bl) <= length (distinct (op aconv) al)
   then (b0, cooper_minf)
   else (a0, cooper_pinf)
in
  let
   (* lint vs t0 = t0, with dedicated proofs *)
   fun lint_eq t0 =
     let
       val th = Thm.symmetric (lint_conv vs t0);
       val (ca, cb) = Thm.dest_equals (Thm.cprop_of th);
     in
       Thm.implies_elim
         \<^instantiate>\<open>a = ca and b = cb in lemma \<open>a \<equiv> b \<Longrightarrow> a = b\<close> for a b :: int by simp\<close>
         th
     end;
   val sths = map lint_eq s0
   val csl = distinct (op aconvc) (map (Thm.cprop_of #> Thm.dest_arg #> Thm.dest_arg1) sths)
   val S = mkISet csl
   val inStab = fold (fn ct => fn tab => Termtab.update (Thm.term_of ct, provein ct S) tab)
                    csl Termtab.empty
   val eqelem_th = Thm.instantiate' [SOME \<^ctyp>\<open>int\<close>] [NONE,NONE, SOME S] eqelem_imp_imp
   val inS =
     let
      fun entry eq =
        let
          val (s,t) = Thm.cprop_of eq |> Thm.dest_arg |> Thm.dest_binop
          val th =
            if s aconvc t
            then the (Termtab.lookup inStab (Thm.term_of s))
            else FWD (Thm.instantiate' [] [SOME s, SOME t] eqelem_th)
              [eq, the (Termtab.lookup inStab (Thm.term_of s))]
        in (Thm.term_of t, th) end
      val tab = fold (Termtab.update o entry) sths Termtab.empty
        in
          fn ct => the (Termtab.lookup tab (Thm.term_of ct))
            handle Option.Option =>
              (writeln ("inS: No theorem for " ^ Syntax.string_of_term ctxt (Thm.term_of ct));
                raise Option.Option)
        end
   in cooper (x, p) cd S dp dvd inS end
end;

fun elim_conv ctxt vs ct =
  (case subst_eq_conv ct of
    SOME th => th
  | NONE => cooper_conv ctxt vs ct);

(* A == A' for an atom or negated atom A: if the atom is a ground relation between integers, it is
   decided in A' with dedicated numeral arithmetic after its linear terms are normalized; otherwise
   A' = A *)
fun ground_eval_conv ctxt ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Not for _\<close> => Conv.arg_conv (ground_eval_conv ctxt) ct
  | t =>
      if is_intrel t andalso not (Term.exists_subterm is_Free t) then
        (Conv.binop_conv (lint_conv []) then_conv ground_atom_conv ctxt) ct
      else
        Thm.reflexive ct);

(* A == A' for an atom or negated atom A outside of the bounded quantifiers, e.g. from
   subst_eq_conv: A' is A normalized as linearize_conv will do for the next quantifier (vs), and
   its atom decided if it is ground or the normalization makes it ground *)
fun outer_atom_conv ctxt vs ct =
  if Term.exists_subterm is_Free (Thm.term_of ct) then
    (linearize_conv ctxt vs then_conv ground_eval_conv ctxt) ct
  else
    ground_eval_conv ctxt ct;

in

(* EX x. P == R for P in NNF, without quantifiers and normalized by linearize_conv for x :: vs:
   R is without quantifiers, its top-level disjunction is nested to the right and its atoms are
   normalized as linearize_conv will do for the next quantifier (vs); the bodies of the bounded
   quantifiers from the elimination are normalized once and before their expansion, such that the
   instances need not be normalized again *)
fun cooperex_conv ctxt vs =
  let
    fun norm cJ =
      literals_conv (linearize_conv ctxt (vs @ [Thm.term_of cJ]));
  in
    unify ctxt then_conv elim_conv ctxt vs then_conv bex_empty_conv ctxt
    then_conv simp_thms_conv ctxt
    then_conv literals_conv (outer_atom_conv ctxt vs)
    then_conv eval_conv ctxt norm
  end;

end

val () =
  let
    val ct = \<^cterm>\<open>\<exists>x::int. 5 * x = 1 * y + 0 \<and> 1 * x \<noteq> 1 * z + 0\<close>;
    val th = cooperex_conv \<^context> [\<^term>\<open>y::int\<close>, \<^term>\<open>z::int\<close>] ct;
  in
    \<^assert> (Thm.term_of (Thm.rhs_of th) aconv
      \<^term>\<open>5 dvd 1 * y + 0 \<and> 1 * y \<noteq> 5 * z + (0::int)\<close>)
  end;

local

fun negates t \<^Const_>\<open>Not for u\<close> = t aconv u
  | negates _ _ = false;

fun conj_idem ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<and> P) \<equiv> P\<close> by simp\<close>;

fun conj_compl ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<and> \<not> P) \<equiv> False\<close> by simp\<close>;

fun compl_conj ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(\<not> P \<and> P) \<equiv> False\<close> by simp\<close>;

fun conj_chain ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for A \<^Const_>\<open>HOL.conj for B _\<close>\<close> =>
      if A aconv B then
        \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> and Q = \<open>Thm.dest_arg (Thm.dest_arg ct)\<close> in
          lemma \<open>(P \<and> (P \<and> Q)) \<equiv> (P \<and> Q)\<close> by simp\<close>
      else
        Thm.reflexive ct
  | _ => Thm.reflexive ct);

fun disj_idem ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<or> P) \<equiv> P\<close> by simp\<close>;

fun disj_compl ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> in lemma \<open>(P \<or> \<not> P) \<equiv> True\<close> by simp\<close>;

fun compl_disj ct =
  \<^instantiate>\<open>P = \<open>Thm.dest_arg ct\<close> in lemma \<open>(\<not> P \<or> P) \<equiv> True\<close> by simp\<close>;

fun disj_chain ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.disj for A \<^Const_>\<open>HOL.disj for B _\<close>\<close> =>
      if A aconv B then
        \<^instantiate>\<open>P = \<open>Thm.dest_arg1 ct\<close> and Q = \<open>Thm.dest_arg (Thm.dest_arg ct)\<close> in
          lemma \<open>(P \<or> (P \<or> Q)) \<equiv> (P \<or> Q)\<close> by simp\<close>
      else
        Thm.reflexive ct
  | _ => Thm.reflexive ct);

in

(* A == A' for a formula A: if A is a conjunction or disjunction, A' is A simplified at the top by
   idempotence and complement; otherwise A' = A *)
fun idem_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for \<^Const_>\<open>Not for A\<close> \<^Const_>\<open>Not for B\<close>\<close> =>
      if A aconv B then
        conj_idem ct
      else if negates A B then
        conj_compl ct
      else if negates B A then
        compl_conj ct
      else
        Thm.reflexive ct
  | \<^Const_>\<open>HOL.conj for A \<^Const_>\<open>Not for B\<close>\<close> =>
      if A aconv B then
        conj_compl ct
      else
        Thm.reflexive ct
  | \<^Const_>\<open>HOL.conj for \<^Const_>\<open>Not for A\<close> B\<close> =>
      if A aconv B then
        compl_conj ct
      else
        conj_chain ct
  | \<^Const_>\<open>HOL.conj for A B\<close> =>
      if A aconv B then
        conj_idem ct
      else
        conj_chain ct
  | \<^Const_>\<open>HOL.disj for \<^Const_>\<open>Not for A\<close> \<^Const_>\<open>Not for B\<close>\<close> =>
      if A aconv B then
        disj_idem ct
      else if negates A B then
        disj_compl ct
      else if negates B A then
        compl_disj ct
      else
        Thm.reflexive ct
  | \<^Const_>\<open>HOL.disj for A \<^Const_>\<open>Not for B\<close>\<close> =>
      if A aconv B then
        disj_compl ct
      else
        Thm.reflexive ct
  | \<^Const_>\<open>HOL.disj for \<^Const_>\<open>Not for A\<close> B\<close> =>
      if A aconv B then
        compl_disj ct
      else
        disj_chain ct
  | \<^Const_>\<open>HOL.disj for A B\<close> =>
      if A aconv B then
        disj_idem ct
      else
        disj_chain ct
  | _ => Thm.reflexive ct);

end;

val () =
  let
    fun check ct t = \<^assert> (Thm.term_of (Thm.rhs_of (idem_conv ct)) aconv t);
  in
    check \<^cterm>\<open>\<not> P \<and> \<not> P\<close> \<^term>\<open>\<not> P\<close>;
    check \<^cterm>\<open>P \<and> \<not> P\<close> \<^term>\<open>False\<close>;
    check \<^cterm>\<open>\<not> P \<and> \<not> \<not> P\<close> \<^term>\<open>False\<close>;
    check \<^cterm>\<open>\<not> P \<and> (\<not> P \<and> Q)\<close> \<^term>\<open>\<not> P \<and> Q\<close>;
    check \<^cterm>\<open>\<not> \<not> P \<or> \<not> P\<close> \<^term>\<open>True\<close>;
    check \<^cterm>\<open>P \<or> (P \<or> Q)\<close> \<^term>\<open>P \<or> Q\<close>;
    check \<^cterm>\<open>P \<or> (Q \<or> P)\<close> \<^term>\<open>P \<or> (Q \<or> P)\<close>
  end;

(* A == A' for a formula A without quantifiers: A' is A with True and False, idempotence and
   complement simplified bottom-up *)
fun bool_simp_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for _ _\<close> =>
      (Conv.binop_conv bool_simp_conv then_conv bool_conv then_conv idem_conv) ct
  | \<^Const_>\<open>HOL.disj for _ _\<close> =>
      (Conv.binop_conv bool_simp_conv then_conv bool_conv then_conv idem_conv) ct
  | \<^Const_>\<open>Not for _\<close> => (Conv.arg_conv bool_simp_conv then_conv bool_conv) ct
  | _ => Thm.reflexive ct);

(* ~ A == B for A in NNF: B is the NNF of ~ A, with True and False, idempotence and complement
   simplified at each conjunction and disjunction *)
fun not_nnf_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Not for \<^Const_>\<open>HOL.conj for _ _\<close>\<close> =>
      let
        val (cA, cB) = Thm.dest_binop (Thm.dest_arg ct);
        val th = \<^instantiate>\<open>A = cA and B = cB in lemma \<open>\<not> (A \<and> B) \<equiv> \<not> A \<or> \<not> B\<close> by simp\<close>;
      in
        Thm.transitive th
          ((Conv.binop_conv not_nnf_conv then_conv bool_conv then_conv idem_conv)
            (Thm.rhs_of th))
      end
  | \<^Const_>\<open>Not for \<^Const_>\<open>HOL.disj for _ _\<close>\<close> =>
      let
        val (cA, cB) = Thm.dest_binop (Thm.dest_arg ct);
        val th = \<^instantiate>\<open>A = cA and B = cB in lemma \<open>\<not> (A \<or> B) \<equiv> \<not> A \<and> \<not> B\<close> by simp\<close>;
      in
        Thm.transitive th
          ((Conv.binop_conv not_nnf_conv then_conv bool_conv then_conv idem_conv) (Thm.rhs_of th))
      end
  | \<^Const_>\<open>Not for \<^Const_>\<open>Not for _\<close>\<close> =>
      \<^instantiate>\<open>A = \<open>Thm.dest_arg (Thm.dest_arg ct)\<close> in lemma \<open>\<not> \<not> A \<equiv> A\<close> by simp\<close>
  | _ => bool_conv ct);

(* A == B for a formula A without quantifiers: B is the NNF of A, as with the simplifier and
   simp_thms and nnf_simps, but in linear time; True and False, idempotence and complement are
   simplified at each conjunction and disjunction *)
fun nnf_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>HOL.conj for _ _\<close> =>
      (Conv.binop_conv nnf_conv then_conv bool_conv then_conv idem_conv) ct
  | \<^Const_>\<open>HOL.disj for _ _\<close> =>
      (Conv.binop_conv nnf_conv then_conv bool_conv then_conv idem_conv) ct
  | \<^Const_>\<open>HOL.implies for _ _\<close> => (Conv.binop_conv nnf_conv then_conv imp_nnf_conv) ct
  | \<^Const_>\<open>HOL.eq \<^Type>\<open>bool\<close> for _ _\<close> =>
      (Conv.binop_conv nnf_conv then_conv iff_nnf_conv) ct
  | \<^Const_>\<open>HOL.eq _ for t u\<close> =>
      if t aconv u then
        refl_true_conv ct
      else
        Thm.reflexive ct
  | \<^Const_>\<open>Not for _\<close> => (Conv.arg_conv nnf_conv then_conv not_nnf_conv) ct
  | _ => Thm.reflexive ct)

and refl_true_conv ct =
  let val cx = Thm.dest_arg ct in
    \<^instantiate>\<open>'a = \<open>Thm.ctyp_of_cterm cx\<close> and x = cx in lemma \<open>(x = x) \<equiv> True\<close> for x :: 'a by simp\<close>
  end

(* (A --> B) == C for A and B in NNF: C is in NNF *)
and imp_nnf_conv ct =
  let val (cA, cB) = Thm.dest_binop ct in
    (case Thm.term_of cB of
      \<^Const_>\<open>True\<close> => \<^instantiate>\<open>A = cA in lemma \<open>(A \<longrightarrow> True) \<equiv> True\<close> by simp\<close>
    | _ =>
        if Thm.term_of cA aconv Thm.term_of cB then
          \<^instantiate>\<open>A = cA in lemma \<open>(A \<longrightarrow> A) \<equiv> True\<close> by simp\<close>
        else
          let val th = \<^instantiate>\<open>A = cA and B = cB in lemma \<open>(A \<longrightarrow> B) \<equiv> \<not> A \<or> B\<close> by simp\<close> in
            Thm.transitive th
              ((Conv.arg1_conv not_nnf_conv then_conv bool_conv then_conv idem_conv)
                (Thm.rhs_of th))
          end)
  end

(* (A = B) == C for propositions A and B in NNF: C is in NNF *)
and iff_nnf_conv ct =
  let
    val (cA, cB) = Thm.dest_binop ct;
    fun not_nnf_rhs th = Thm.transitive th (not_nnf_conv (Thm.rhs_of th));
  in
    (case Thm.term_of ct of
      \<^Const_>\<open>HOL.eq _ for \<^Const_>\<open>True\<close> _\<close> =>
        \<^instantiate>\<open>B = cB in lemma \<open>(True = B) \<equiv> B\<close> by simp\<close>
    | \<^Const_>\<open>HOL.eq _ for _ \<^Const_>\<open>True\<close>\<close> =>
        \<^instantiate>\<open>A = cA in lemma \<open>(A = True) \<equiv> A\<close> by simp\<close>
    | \<^Const_>\<open>HOL.eq _ for \<^Const_>\<open>False\<close> _\<close> =>
        not_nnf_rhs \<^instantiate>\<open>B = cB in lemma \<open>(False = B) \<equiv> \<not> B\<close> by simp\<close>
    | \<^Const_>\<open>HOL.eq _ for _ \<^Const_>\<open>False\<close>\<close> =>
        not_nnf_rhs \<^instantiate>\<open>A = cA in lemma \<open>(A = False) \<equiv> \<not> A\<close> by simp\<close>
    | _ =>
        if Thm.term_of cA aconv Thm.term_of cB then
          refl_true_conv ct
        else
          let
            val th =
              \<^instantiate>\<open>A = cA and B = cB in
                lemma \<open>(A = B) \<equiv> (A \<and> B) \<or> (\<not> A \<and> \<not> B)\<close> by (simp only: nnf_simps)\<close>;
            val conj_conv = bool_conv then_conv idem_conv;
          in
            Thm.transitive th
              ((Conv.combination_conv
                  (Conv.arg_conv conj_conv)
                  (Conv.binop_conv not_nnf_conv then_conv conj_conv)
                then_conv bool_conv then_conv idem_conv)
                (Thm.rhs_of th))
          end)
  end;

val () =
  let
    fun check ct t = \<^assert> (Thm.term_of (Thm.rhs_of (nnf_conv ct)) aconv t);
  in
    check \<^cterm>\<open>(P \<and> Q) \<longrightarrow> True\<close> \<^term>\<open>True\<close>;
    check \<^cterm>\<open>True = (P \<and> Q)\<close> \<^term>\<open>P \<and> Q\<close>;
    check \<^cterm>\<open>(P \<or> Q) = False\<close> \<^term>\<open>\<not> P \<and> \<not> Q\<close>;
    check \<^cterm>\<open>False = True\<close> \<^term>\<open>False\<close>;
    check \<^cterm>\<open>(P :: bool) = Q\<close> \<^term>\<open>(P \<and> Q) \<or> (\<not> P \<and> \<not> Q)\<close>
  end;

fun integer_nnf_conv ctxt env =
  nnf_conv then_conv literals_conv (linearize_conv ctxt env);

local

(* (x, A, B) for EX x. A' with A' a binary connective applied to A and B, where x is a fresh free
   variable: no certification is needed, unlike with Thm.cterm_of *)
fun dest_ex_binop ct =
  let
    val (cx, cbody) = Thm.dest_abs_global (Thm.dest_arg ct);
    val (cA, cB) = Thm.dest_binop cbody;
  in (cx, cA, cB) end;

in

(* EX x. P == R: R is EX x. P with the quantifier moved inwards over disjunctions and conjunctions
   as far as possible, and removed where x does not occur *)
fun miniscope_conv ct =
  (case Thm.term_of ct of
    \<^Const_>\<open>Ex \<^Type>\<open>int\<close> for \<open>Abs (_, _, \<^Const_>\<open>HOL.disj for _ _\<close>)\<close>\<close> =>
      let
        val (cx, cA, cB) = dest_ex_binop ct;
        val th =
          \<^instantiate>\<open>P = \<open>Thm.lambda cx cA\<close> and Q = \<open>Thm.lambda cx cB\<close> in
            lemma \<open>(\<exists>x. P x \<or> Q x) \<equiv> (\<exists>x. P x) \<or> (\<exists>x. Q x)\<close> for P Q :: \<open>int \<Rightarrow> bool\<close>
            by (simp only: ex_disj_distrib)\<close>;
      in Thm.transitive th (Conv.binop_conv miniscope_conv (Thm.rhs_of th)) end
  | \<^Const_>\<open>Ex \<^Type>\<open>int\<close> for \<open>Abs (_, _, \<^Const_>\<open>HOL.conj for A B\<close>)\<close>\<close> =>
      if not (Term.loose_bvar1 (A, 0)) then
        let
          val (cx, cA, cB) = dest_ex_binop ct;
          val th =
            \<^instantiate>\<open>A = cA and Q = \<open>Thm.lambda cx cB\<close> in
              lemma \<open>(\<exists>x. A \<and> Q x) \<equiv> A \<and> (\<exists>x. Q x)\<close> for Q :: \<open>int \<Rightarrow> bool\<close> by simp\<close>;
        in Thm.transitive th (Conv.arg_conv miniscope_conv (Thm.rhs_of th)) end
      else if not (Term.loose_bvar1 (B, 0)) then
        let
          val (cx, cA, cB) = dest_ex_binop ct;
          val th =
            \<^instantiate>\<open>P = \<open>Thm.lambda cx cA\<close> and B = cB in
              lemma \<open>(\<exists>x. P x \<and> B) \<equiv> (\<exists>x. P x) \<and> B\<close> for P :: \<open>int \<Rightarrow> bool\<close> by simp\<close>;
        in Thm.transitive th (Conv.arg1_conv miniscope_conv (Thm.rhs_of th)) end
      else
        Thm.reflexive ct
  | \<^Const_>\<open>Ex \<^Type>\<open>int\<close> for \<open>Abs (_, _, P)\<close>\<close> =>
      if Term.loose_bvar1 (P, 0) then
        Thm.reflexive ct
      else
        let val cP = #2 (Thm.dest_abs_global (Thm.dest_arg ct)) in
          \<^instantiate>\<open>P = cP in lemma \<open>(\<exists>x::int. P) \<equiv> P\<close> by simp\<close>
        end
  | _ => Thm.reflexive ct);

end;

(* EX x. P == R for P in NNF and without quantifiers, before the elimination of x: R is EX x. P with
   True and False, idempotence and complement simplified in P and the quantifier miniscoped by
   miniscope_conv; R is not quantifier-free in general, but its only quantifiers are EX x. Q whose
   body Q contains x and is neither a disjunction nor a conjunction with an operand without x: the
   disjuncts are eliminated separately *)
fun simpex_conv ctxt =
  Conv.arg_conv (Conv.abs_conv (K bool_simp_conv) ctxt) then_conv miniscope_conv;

val conv_ss =
  HOL_basic_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps (@{thms simp_thms} @ take 4 @{thms ex_simps} @
      not_all :: @{thms all_not_ex ex_disj_distrib}));

fun conv ctxt p =
  Qelim.gen_qelim_conv ctxt
    (Simplifier.rewrite (put_simpset conv_ss ctxt))
    (Simplifier.rewrite (put_simpset presburger_ss ctxt))
    (simpex_conv ctxt)
    (cons o Thm.term_of) (Misc_Legacy.term_frees (Thm.term_of p))
    (linearize_conv ctxt) (integer_nnf_conv ctxt)
    (cooperex_conv ctxt) p
  handle CTERM _ => raise COOPER "bad cterm"
       | THM _ => raise COOPER "bad thm"
       | TYPE _ => raise COOPER "bad type"

fun add_bools t =
  let
    val ops = [\<^term>\<open>(=) :: int => _\<close>, \<^term>\<open>(<) :: int => _\<close>, \<^term>\<open>(<=) :: int => _\<close>,
      \<^term>\<open>HOL.conj\<close>, \<^term>\<open>HOL.disj\<close>, \<^term>\<open>HOL.implies\<close>, \<^term>\<open>(=) :: bool => _\<close>,
      \<^term>\<open>Not\<close>, \<^term>\<open>All :: (int => _) => _\<close>,
      \<^term>\<open>Ex :: (int => _) => _\<close>, \<^term>\<open>True\<close>, \<^term>\<open>False\<close>];
    val is_op = member (op =) ops;
    val skip = not (fastype_of t = HOLogic.boolT)
  in case t of
      (l as f $ a) $ b => if skip orelse is_op f then add_bools b o add_bools l
              else insert (op aconv) t
    | f $ a => if skip orelse is_op f then add_bools a o add_bools f
              else insert (op aconv) t
    | Abs _ => add_bools (snd (Term.dest_abs_global t))
    | _ => if skip orelse is_op t then I else insert (op aconv) t
  end;

fun descend vs (abs as (_, xT, _)) =
  let val ((xn', _), p') = Term.dest_abs_global (Abs abs)
  in ((xn', xT) :: vs, p') end;

local structure Proc = Cooper_Procedure in

fun num_of_term vs (Free vT) = Proc.Bound (Proc.nat_of_integer (find_index (fn vT' => vT' = vT) vs))
  | num_of_term vs (Term.Bound i) = Proc.Bound (Proc.nat_of_integer i)
  | num_of_term vs \<^term>\<open>0::int\<close> = Proc.C (Proc.Int_of_integer 0)
  | num_of_term vs \<^term>\<open>1::int\<close> = Proc.C (Proc.Int_of_integer 1)
  | num_of_term vs (t as Const (\<^const_name>\<open>numeral\<close>, _) $ _) =
      Proc.C (Proc.Int_of_integer (dest_number t))
  | num_of_term vs (Const (\<^const_name>\<open>Groups.uminus\<close>, _) $ t') =
      Proc.Neg (num_of_term vs t')
  | num_of_term vs (Const (\<^const_name>\<open>Groups.plus\<close>, _) $ t1 $ t2) =
      Proc.Add (num_of_term vs t1, num_of_term vs t2)
  | num_of_term vs (Const (\<^const_name>\<open>Groups.minus\<close>, _) $ t1 $ t2) =
      Proc.Sub (num_of_term vs t1, num_of_term vs t2)
  | num_of_term vs (Const (\<^const_name>\<open>Groups.times\<close>, _) $ t1 $ t2) =
     (case perhaps_number t1
       of SOME n => Proc.Mul (Proc.Int_of_integer n, num_of_term vs t2)
        | NONE => (case perhaps_number t2
           of SOME n => Proc.Mul (Proc.Int_of_integer n, num_of_term vs t1)
            | NONE => raise COOPER "reification: unsupported kind of multiplication"))
  | num_of_term _ _ = raise COOPER "reification: bad term";

fun fm_of_term ps vs (Const (\<^const_name>\<open>True\<close>, _)) = Proc.T
  | fm_of_term ps vs (Const (\<^const_name>\<open>False\<close>, _)) = Proc.F
  | fm_of_term ps vs (Const (\<^const_name>\<open>HOL.conj\<close>, _) $ t1 $ t2) =
      Proc.And (fm_of_term ps vs t1, fm_of_term ps vs t2)
  | fm_of_term ps vs (Const (\<^const_name>\<open>HOL.disj\<close>, _) $ t1 $ t2) =
      Proc.Or (fm_of_term ps vs t1, fm_of_term ps vs t2)
  | fm_of_term ps vs (Const (\<^const_name>\<open>HOL.implies\<close>, _) $ t1 $ t2) =
      Proc.Imp (fm_of_term ps vs t1, fm_of_term ps vs t2)
  | fm_of_term ps vs (\<^term>\<open>(=) :: bool => _ \<close> $ t1 $ t2) =
      Proc.Iff (fm_of_term ps vs t1, fm_of_term ps vs t2)
  | fm_of_term ps vs (Const (\<^const_name>\<open>Not\<close>, _) $ t') =
      Proc.Not (fm_of_term ps vs t')
  | fm_of_term ps vs (Const (\<^const_name>\<open>Ex\<close>, _) $ Abs abs) =
      Proc.E (uncurry (fm_of_term ps) (descend vs abs))
  | fm_of_term ps vs (Const (\<^const_name>\<open>All\<close>, _) $ Abs abs) =
      Proc.A (uncurry (fm_of_term ps) (descend vs abs))
  | fm_of_term ps vs (\<^term>\<open>(=) :: int => _\<close> $ t1 $ t2) =
      Proc.Eq (Proc.Sub (num_of_term vs t1, num_of_term vs t2))
  | fm_of_term ps vs (Const (\<^const_name>\<open>Orderings.less_eq\<close>, _) $ t1 $ t2) =
      Proc.Le (Proc.Sub (num_of_term vs t1, num_of_term vs t2))
  | fm_of_term ps vs (Const (\<^const_name>\<open>Orderings.less\<close>, _) $ t1 $ t2) =
      Proc.Lt (Proc.Sub (num_of_term vs t1, num_of_term vs t2))
  | fm_of_term ps vs (Const (\<^const_name>\<open>Rings.dvd\<close>, _) $ t1 $ t2) =
     (case perhaps_number t1
       of SOME n => Proc.Dvd (Proc.Int_of_integer n, num_of_term vs t2)
        | NONE => raise COOPER "reification: unsupported dvd")
  | fm_of_term ps vs t = let val n = find_index (fn t' => t aconv t') ps
      in if n > 0 then Proc.Closed (Proc.nat_of_integer n) else raise COOPER "reification: unknown term" end;

fun term_of_num vs (Proc.C i) = HOLogic.mk_number HOLogic.intT (Proc.integer_of_int i)
  | term_of_num vs (Proc.Bound n) = Free (nth vs (Proc.integer_of_nat n))
  | term_of_num vs (Proc.Neg t') =
      \<^term>\<open>uminus :: int => _\<close> $ term_of_num vs t'
  | term_of_num vs (Proc.Add (t1, t2)) =
      \<^term>\<open>(+) :: int => _\<close> $ term_of_num vs t1 $ term_of_num vs t2
  | term_of_num vs (Proc.Sub (t1, t2)) =
      \<^term>\<open>(-) :: int => _\<close> $ term_of_num vs t1 $ term_of_num vs t2
  | term_of_num vs (Proc.Mul (i, t2)) =
      \<^term>\<open>(*) :: int => _\<close> $ HOLogic.mk_number HOLogic.intT (Proc.integer_of_int i) $ term_of_num vs t2
  | term_of_num vs (Proc.CN (n, i, t')) =
      term_of_num vs (Proc.Add (Proc.Mul (i, Proc.Bound n), t'));

fun term_of_fm ps vs Proc.T = \<^term>\<open>True\<close>
  | term_of_fm ps vs Proc.F = \<^term>\<open>False\<close>
  | term_of_fm ps vs (Proc.And (t1, t2)) = HOLogic.conj $ term_of_fm ps vs t1 $ term_of_fm ps vs t2
  | term_of_fm ps vs (Proc.Or (t1, t2)) = HOLogic.disj $ term_of_fm ps vs t1 $ term_of_fm ps vs t2
  | term_of_fm ps vs (Proc.Imp (t1, t2)) = HOLogic.imp $ term_of_fm ps vs t1 $ term_of_fm ps vs t2
  | term_of_fm ps vs (Proc.Iff (t1, t2)) = \<^term>\<open>(=) :: bool => _\<close> $ term_of_fm ps vs t1 $ term_of_fm ps vs t2
  | term_of_fm ps vs (Proc.Not t') = HOLogic.Not $ term_of_fm ps vs t'
  | term_of_fm ps vs (Proc.Eq t') = \<^term>\<open>(=) :: int => _ \<close> $ term_of_num vs t'$ \<^term>\<open>0::int\<close>
  | term_of_fm ps vs (Proc.NEq t') = term_of_fm ps vs (Proc.Not (Proc.Eq t'))
  | term_of_fm ps vs (Proc.Lt t') = \<^term>\<open>(<) :: int => _ \<close> $ term_of_num vs t' $ \<^term>\<open>0::int\<close>
  | term_of_fm ps vs (Proc.Le t') = \<^term>\<open>(<=) :: int => _ \<close> $ term_of_num vs t' $ \<^term>\<open>0::int\<close>
  | term_of_fm ps vs (Proc.Gt t') = \<^term>\<open>(<) :: int => _ \<close> $ \<^term>\<open>0::int\<close> $ term_of_num vs t'
  | term_of_fm ps vs (Proc.Ge t') = \<^term>\<open>(<=) :: int => _ \<close> $ \<^term>\<open>0::int\<close> $ term_of_num vs t'
  | term_of_fm ps vs (Proc.Dvd (i, t')) = \<^term>\<open>(dvd) :: int => _ \<close> $
      HOLogic.mk_number HOLogic.intT (Proc.integer_of_int i) $ term_of_num vs t'
  | term_of_fm ps vs (Proc.NDvd (i, t')) = term_of_fm ps vs (Proc.Not (Proc.Dvd (i, t')))
  | term_of_fm ps vs (Proc.Closed n) = nth ps (Proc.integer_of_nat n)
  | term_of_fm ps vs (Proc.NClosed n) = term_of_fm ps vs (Proc.Not (Proc.Closed n));

fun procedure t =
  let
    val vs = Term.add_frees t [];
    val ps = add_bools t [];
  in (term_of_fm ps vs o Proc.pa o fm_of_term ps vs) t end;

end;

val (_, oracle) =
  Theory.setup_result (Thm.add_oracle (\<^binding>\<open>cooper\<close>,
    (fn (ctxt, t) =>
      (Thm.cterm_of ctxt o Logic.mk_equals o apply2 HOLogic.mk_Trueprop)
        (t, procedure t))));

val comp_ss =
  HOL_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps @{thms semiring_norm});

fun strip_objimp ct =
  (case Thm.term_of ct of
    Const (\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ _ =>
      let val (A, B) = Thm.dest_binop ct
      in A :: strip_objimp B end
  | _ => [ct]);

fun strip_objall ct =
 case Thm.term_of ct of
  Const (\<^const_name>\<open>All\<close>, _) $ Abs _ =>
   let val (a,(v,t')) = (apsnd Thm.dest_abs_global o Thm.dest_comb) ct
   in apfst (cons (a,v)) (strip_objall t')
   end
| _ => ([],ct);

local
  val all_maxscope_ss =
    HOL_basic_ss
    |> Simplifier.simpset_map \<^context>
      (Simplifier.add_simps (map (fn th => th RS sym) @{thms all_simps}))
in
fun thin_prems_tac ctxt P =
  simp_tac (put_simpset all_maxscope_ss ctxt) THEN'
  CSUBGOAL (fn (p', i) =>
    let
     val (qvs, p) = strip_objall (Thm.dest_arg p')
     val (ps, c) = split_last (strip_objimp p)
     val qs = filter P ps
     val q = if P c then c else \<^cterm>\<open>False\<close>
     val ng = fold_rev (fn (a,v) => fn t => Thm.apply a (Thm.lambda v t)) qvs
         (fold_rev (fn p => fn q => Thm.apply (Thm.apply \<^cterm>\<open>HOL.implies\<close> p) q) qs q)
     val g = Thm.apply (Thm.apply \<^cterm>\<open>(==>)\<close> (HOLogic.mk_judgment ng)) p'
     val ntac = (case qs of [] => q aconvc \<^cterm>\<open>False\<close>
                         | _ => false)
    in
      if ntac then no_tac
      else
        (case \<^try>\<open>Goal.prove_internal ctxt [] g (K (blast_tac (put_claset HOL_cs ctxt) 1))\<close> of
          NONE => no_tac
        | SOME r => resolve_tac ctxt [r] i)
    end)
end;

local
 fun isnum t = case t of
   Const(\<^const_name>\<open>Groups.zero\<close>,_) => true
 | Const(\<^const_name>\<open>Groups.one\<close>,_) => true
 | \<^term>\<open>Suc\<close>$s => isnum s
 | \<^term>\<open>nat\<close>$s => isnum s
 | \<^term>\<open>int\<close>$s => isnum s
 | Const(\<^const_name>\<open>Groups.uminus\<close>,_)$s => isnum s
 | Const(\<^const_name>\<open>Groups.plus\<close>,_)$l$r => isnum l andalso isnum r
 | Const(\<^const_name>\<open>Groups.times\<close>,_)$l$r => isnum l andalso isnum r
 | Const(\<^const_name>\<open>Groups.minus\<close>,_)$l$r => isnum l andalso isnum r
 | Const(\<^const_name>\<open>Power.power\<close>,_)$l$r => isnum l andalso isnum r
 | Const(\<^const_name>\<open>Rings.modulo\<close>,_)$l$r => isnum l andalso isnum r
 | Const(\<^const_name>\<open>Rings.divide\<close>,_)$l$r => isnum l andalso isnum r
 | _ => is_number t orelse can HOLogic.dest_nat t

 fun ty cts t =
  if not (member (op =) [HOLogic.intT, HOLogic.natT, HOLogic.boolT] (Thm.typ_of_cterm t))
  then false
  else case Thm.term_of t of
    c$l$r => if member (op =) [\<^term>\<open>(*)::int => _\<close>, \<^term>\<open>(*)::nat => _\<close>] c
             then not (isnum l orelse isnum r)
             else not (member (op aconv) cts c)
  | c$_ => not (member (op aconv) cts c)
  | c => not (member (op aconv) cts c)

 val term_constants =
  let fun h acc t = case t of
    Const _ => insert (op aconv) t acc
  | a$b => h (h acc a) b
  | Abs (_,_,t) => h acc t
  | _ => acc
 in h [] end;
in
fun is_relevant ctxt ct =
 subset (op aconv) (term_constants (Thm.term_of ct), snd (get ctxt))
 andalso
  forall (fn Free (_, T) => member (op =) [\<^typ>\<open>int\<close>, \<^typ>\<open>nat\<close>] T)
    (Misc_Legacy.term_frees (Thm.term_of ct))
 andalso
  forall (fn Var (_, T) => member (op =) [\<^typ>\<open>int\<close>, \<^typ>\<open>nat\<close>] T)
    (Misc_Legacy.term_vars (Thm.term_of ct));

fun int_nat_terms ctxt ct =
 let
  val cts = snd (get ctxt)
  fun h acc t = if ty cts t then insert (op aconvc) t acc else
   case Thm.term_of t of
    _$_ => h (h acc (Thm.dest_arg t)) (Thm.dest_fun t)
  | Abs _ => Thm.dest_abs_global t ||> h acc |> uncurry (remove (op aconvc))
  | _ => acc
 in h [] ct end
end;

fun generalize_tac ctxt f = CSUBGOAL (fn (p, _) => PRIMITIVE (fn st =>
 let
   fun all x t =
    Thm.apply (Thm.cterm_of ctxt (Logic.all_const (Thm.typ_of_cterm x))) (Thm.lambda x t)
   val ts = sort Thm.fast_term_ord (f p)
   val p' = fold_rev all ts p
 in Thm.implies_intr p' (Thm.implies_elim st (fold Thm.forall_elim ts (Thm.assume p'))) end));

local
val ss1 =
  comp_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps (@{thms simp_thms} @
            (@{thm nat_numeral} RS sym) :: @{thms int_dvd_int_iff [symmetric] of_nat_add of_nat_mult}
        @ map (fn r => r RS sym) @{thms int_int_eq zle_int of_nat_less_iff [where ?'a = int]})
    #> Splitter.add_split @{thm zdiff_int_split})

val ss2 =
  HOL_basic_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps @{thms nat_0_le of_nat_numeral
              all_nat ex_nat zero_le_numeral
              le_numeral_extra(3) of_nat_0 of_nat_1 Suc_eq_plus1}
    #> fold Simplifier.add_cong @{thms conj_le_cong imp_le_cong})
val div_mod_ss =
  HOL_basic_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simps @{thms simp_thms
      mod_eq_0_iff_dvd mod_add_left_eq mod_add_right_eq
      mod_add_eq div_add1_eq [symmetric] div_add1_eq [symmetric]
      mod_self mod_by_0 div_by_0
      div_0 mod_0 div_by_1 mod_by_1
      div_by_Suc_0 mod_by_Suc_0 Suc_eq_plus1
      ac_simps}
    #> Simplifier.add_proc \<^simproc>\<open>cancel_div_mod_nat\<close>
    #> Simplifier.add_proc \<^simproc>\<open>cancel_div_mod_int\<close>)
val splits_ss =
  comp_ss
  |> Simplifier.simpset_map \<^context>
    (Simplifier.add_simp @{thm minus_div_mult_eq_mod [symmetric]}
    #> fold Splitter.add_split
        @{thms split_zdiv split_zmod split_div' split_min split_max abs_split})
in

fun nat_to_int_tac ctxt =
  simp_tac (put_simpset ss1 ctxt) THEN_ALL_NEW
  simp_tac (put_simpset ss2 ctxt) THEN_ALL_NEW
  simp_tac (put_simpset comp_ss ctxt);

fun div_mod_tac ctxt = simp_tac (put_simpset div_mod_ss ctxt);
fun splits_tac ctxt = simp_tac (put_simpset splits_ss ctxt);

end;

fun core_tac ctxt = CSUBGOAL (fn (p, i) =>
   let
     val cpth =
       if Config.get ctxt quick_and_dirty
       then oracle (ctxt, Envir.beta_norm (Envir.eta_long [] (Thm.term_of (Thm.dest_arg p))))
       else Conv.arg_conv (conv ctxt) p
     val p' = Thm.rhs_of cpth
     val th = Thm.implies_intr p' (Thm.equal_elim (Thm.symmetric cpth) (Thm.assume p'))
   in resolve_tac ctxt [th] i end
   handle COOPER _ => no_tac);

fun finish_tac ctxt q = SUBGOAL (fn (_, i) =>
  (if q then I else TRY) (resolve_tac ctxt [TrueI] i));

fun tac elim add_ths del_ths = Subgoal.FOCUS_PARAMS (fn {context = ctxt, ...} =>
  let
    val simpset_ctxt =
      put_simpset (fst (get ctxt)) ctxt
        |> Simplifier.del_simps del_ths
        |> Simplifier.add_simps add_ths
  in
    Method.insert_tac ctxt (rev (Named_Theorems.get ctxt \<^named_theorems>\<open>arith\<close>))
    THEN_ALL_NEW Object_Logic.full_atomize_tac ctxt
    THEN_ALL_NEW CONVERSION Thm.eta_long_conversion
    THEN_ALL_NEW simp_tac simpset_ctxt
    THEN_ALL_NEW (TRY o generalize_tac ctxt (int_nat_terms ctxt))
    THEN_ALL_NEW Object_Logic.full_atomize_tac ctxt
    THEN_ALL_NEW (thin_prems_tac ctxt (is_relevant ctxt))
    THEN_ALL_NEW Object_Logic.full_atomize_tac ctxt
    THEN_ALL_NEW div_mod_tac ctxt
    THEN_ALL_NEW splits_tac ctxt
    THEN_ALL_NEW simp_tac simpset_ctxt
    THEN_ALL_NEW CONVERSION Thm.eta_long_conversion
    THEN_ALL_NEW nat_to_int_tac ctxt
    THEN_ALL_NEW core_tac ctxt
    THEN_ALL_NEW finish_tac ctxt elim
  end 1);


(* attribute syntax *)

local

fun keyword k = Scan.lift (Args.$$$ k -- Args.colon) >> K ();

val constsN = "consts";
val any_keyword = keyword constsN
val thms = Scan.repeats (Scan.unless any_keyword Attrib.multi_thm);
val terms = thms >> map (Thm.term_of o Drule.dest_term);

fun optional scan = Scan.optional scan [];

in

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>presburger\<close>
      ((Scan.lift (Args.$$$ "del") |-- optional (keyword constsN |-- terms)) >> del ||
        optional (keyword constsN |-- terms) >> add) "data for Cooper's algorithm"
    #> Arith_Data.add_tactic "Presburger arithmetic" (tac true [] []));

end;

end;
