(*  Title:      HOL/Tools/numeral_conv.ML
    Author:     Stefan Berghofer, TU Muenchen
    Author:     Martin Desharnais-Schäfer, LMU München

Proof-producing evaluation of comparisons, equalities, divisibilities, successors, sums and products
of numerals in normal form (0, 1, numeral n, - 1, - numeral n), by direct instantiation of lemmas
(without the simplifier).
*)

signature NUMERAL_CONV =
sig
  val le_num_conv: cterm -> cterm -> thm
  val less_num_conv: cterm -> cterm -> thm
  val inc_conv: cterm -> thm
  val add_num_conv: cterm -> cterm -> thm
  val mult_num_conv: cterm -> cterm -> thm

  (* Partially apply the following functions to the ctyp once and reuse the result: They perform
     some precomputation. *)
  val mk_number: ctyp -> int -> cterm
  val mk_neg_number: ctyp -> int -> cterm
  val le_conv: ctyp -> cterm -> cterm -> thm
  val less_conv: ctyp -> cterm -> cterm -> thm
  val le_neg_conv: ctyp -> cterm -> cterm -> thm
  val less_neg_conv: ctyp -> cterm -> cterm -> thm
  val plus1_conv: ctyp -> cterm -> thm
  val plus_conv: ctyp -> cterm -> cterm -> thm
  val times_conv: ctyp -> cterm -> cterm -> thm
  val times_neg_conv: ctyp -> cterm -> cterm -> thm
  val eq_conv: ctyp -> cterm -> cterm -> thm
  val eq_neg_conv: ctyp -> cterm -> cterm -> thm
  val dvd_conv: ctyp -> cterm -> cterm -> thm

  (* The first argument is mk_neg_number partially applied to the same ctyp, such that it can be
     shared. *)
  val plus_neg_conv: (int -> cterm) -> ctyp -> cterm -> cterm -> thm
  val dvd_neg_conv: (int -> cterm) -> ctyp -> cterm -> cterm -> thm
end;

structure Numeral_Conv: NUMERAL_CONV =
struct

(* comparison of binary numbers: th proves A == m <= n, resp. A == m < n; time linear in the number
   of bits of the shorter number; tail-recursive *)

fun le_num th m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (\<^Const_>\<open>Num.One\<close>, _) =>
      Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One \<le> n \<equiv> True\<close> by simp\<close>
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let val m = Thm.dest_arg m in
        Thm.transitive th \<^instantiate>\<open>m in lemma \<open>Num.Bit0 m \<le> Num.One \<equiv> False\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let val m = Thm.dest_arg m in
        Thm.transitive th \<^instantiate>\<open>m in lemma \<open>Num.Bit1 m \<le> Num.One \<equiv> False\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m \<le> Num.Bit0 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m \<le> Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m \<le> Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m \<le> Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | _ => raise CTERM ("le_num", [m, n]))

and less_num th m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (_, \<^Const_>\<open>Num.One\<close>) =>
      Thm.transitive th \<^instantiate>\<open>m in lemma \<open>m < Num.One \<equiv> False\<close> by simp\<close>
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val n = Thm.dest_arg n in
        Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One < Num.Bit0 n \<equiv> True\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val n = Thm.dest_arg n in
        Thm.transitive th \<^instantiate>\<open>n in lemma \<open>Num.One < Num.Bit1 n \<equiv> True\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m < Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        le_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit0 m < Num.Bit1 n \<equiv> m \<le> n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m < Num.Bit1 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val m = Thm.dest_arg m and n = Thm.dest_arg n in
        less_num (Thm.transitive th
          \<^instantiate>\<open>m and n in lemma \<open>Num.Bit1 m < Num.Bit0 n \<equiv> m < n\<close> by simp\<close>) m n
      end
  | _ => raise CTERM ("less_num", [m, n]));

fun le_num_conv m n =
  le_num (Thm.reflexive \<^instantiate>\<open>m and n in cterm \<open>m \<le> n\<close> for m n :: num\<close>) m n;

fun less_num_conv m n =
  less_num (Thm.reflexive \<^instantiate>\<open>m and n in cterm \<open>m < n\<close> for m n :: num\<close>) m n;


(* successor of binary numbers: Num.inc n == m; the recursion follows the carry and thus takes
   time linear in the number of bits of n in the worst case (when n + 1 is a power of 2) and
   constant time on average over successive numbers *)

fun inc_conv n =
  (case Thm.term_of n of
    \<^Const_>\<open>Num.One\<close> => @{lemma \<open>Num.inc Num.One \<equiv> Num.Bit0 Num.One\<close> by simp}
  | \<^Const_>\<open>Num.Bit0 for _\<close> =>
      let val n = Thm.dest_arg n in
        \<^instantiate>\<open>n in lemma \<open>Num.inc (Num.Bit0 n) \<equiv> Num.Bit1 n\<close> by simp\<close>
      end
  | \<^Const_>\<open>Num.Bit1 for _\<close> =>
      let
        val n = Thm.dest_arg n;
        val th = inc_conv n;
        val m = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>n and m in lemma \<open>Num.inc n \<equiv> m \<Longrightarrow> Num.inc (Num.Bit1 n) \<equiv> Num.Bit0 m\<close>
            by simp\<close>
          th
      end
  | _ => raise CTERM ("inc_conv", [n]));


(* addition of binary numbers: m + n == r; the recursion follows the bits of the shorter number and
   then the carry, and thus takes time linear in the number of bits of the longer number *)

fun add_num_conv m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.One\<close>) =>
      @{lemma \<open>Num.One + Num.One \<equiv> Num.Bit0 Num.One\<close> by simp}
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let val n = Thm.dest_arg n in
        \<^instantiate>\<open>n in lemma \<open>Num.One + Num.Bit0 n \<equiv> Num.Bit1 n\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.One\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let
        val n = Thm.dest_arg n;
        val th = inc_conv n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>n and r in
            lemma \<open>Num.inc n \<equiv> r \<Longrightarrow> Num.One + Num.Bit1 n \<equiv> Num.Bit0 r\<close> by (simp add: add_One)\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let val m = Thm.dest_arg m in
        \<^instantiate>\<open>m in lemma \<open>Num.Bit0 m + Num.One \<equiv> Num.Bit1 m\<close> by simp\<close>
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.One\<close>) =>
      let
        val m = Thm.dest_arg m;
        val th = inc_conv m;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and r in
            lemma \<open>Num.inc m \<equiv> r \<Longrightarrow> Num.Bit1 m + Num.One \<equiv> Num.Bit0 r\<close> by (simp add: add_One)\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th = add_num_conv m n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>m + n \<equiv> r \<Longrightarrow> Num.Bit0 m + Num.Bit0 n \<equiv> Num.Bit0 r\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th = add_num_conv m n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>m + n \<equiv> r \<Longrightarrow> Num.Bit0 m + Num.Bit1 n \<equiv> Num.Bit1 r\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th = add_num_conv m n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>m + n \<equiv> r \<Longrightarrow> Num.Bit1 m + Num.Bit0 n \<equiv> Num.Bit1 r\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th1 = add_num_conv m n;
        val s = Thm.rhs_of th1;
        val th2 = inc_conv s;
        val r = Thm.rhs_of th2;
      in
        Thm.implies_elim
          (Thm.implies_elim
            \<^instantiate>\<open>m and n and s and r in
              lemma \<open>m + n \<equiv> s \<Longrightarrow> Num.inc s \<equiv> r \<Longrightarrow> Num.Bit1 m + Num.Bit1 n \<equiv> Num.Bit0 r\<close>
                by (simp add: add_One)\<close>
            th1)
          th2
      end
  | _ => raise CTERM ("add_num_conv", [m, n]));


(* multiplication of binary numbers: m * n == r; the recursion follows the bits of both numbers,
   with one addition for each pair of 1 bits, and thus takes time quadratic in the number of bits *)

fun mult_num_conv m n =
  (case (Thm.term_of m, Thm.term_of n) of
    (\<^Const_>\<open>Num.One\<close>, _) =>
      \<^instantiate>\<open>n in lemma \<open>Num.One * n \<equiv> n\<close> by simp\<close>
  | (_, \<^Const_>\<open>Num.One\<close>) =>
      \<^instantiate>\<open>m in lemma \<open>m * Num.One \<equiv> m\<close> by simp\<close>
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th = mult_num_conv m n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>m * n \<equiv> r \<Longrightarrow> Num.Bit0 m * Num.Bit0 n \<equiv> Num.Bit0 (Num.Bit0 r)\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit0 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let
        val th = mult_num_conv (Thm.dest_arg m) n;
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>m * Num.Bit1 n \<equiv> r \<Longrightarrow> Num.Bit0 m * Num.Bit1 n \<equiv> Num.Bit0 r\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit0 for _\<close>) =>
      let
        val th = mult_num_conv m (Thm.dest_arg n);
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val r = Thm.rhs_of th;
      in
        Thm.implies_elim
          \<^instantiate>\<open>m and n and r in
            lemma \<open>Num.Bit1 m * n \<equiv> r \<Longrightarrow> Num.Bit1 m * Num.Bit0 n \<equiv> Num.Bit0 r\<close> by simp\<close>
          th
      end
  | (\<^Const_>\<open>Num.Bit1 for _\<close>, \<^Const_>\<open>Num.Bit1 for _\<close>) =>
      let
        val m = Thm.dest_arg m and n = Thm.dest_arg n;
        val th1 = mult_num_conv m n;
        val p = Thm.rhs_of th1;
        val th2 = add_num_conv m n;
        val s = Thm.rhs_of th2;
        val th3 = add_num_conv s (Thm.apply \<^cterm>\<open>Num.Bit0\<close> p);
        val r = Thm.rhs_of th3;
      in
        Thm.implies_elim (Thm.implies_elim (Thm.implies_elim
          \<^instantiate>\<open>m and n and p and s and r in
            lemma \<open>m * n \<equiv> p \<Longrightarrow> m + n \<equiv> s \<Longrightarrow> s + Num.Bit0 p \<equiv> r \<Longrightarrow>
              Num.Bit1 m * Num.Bit1 n \<equiv> Num.Bit1 r\<close> by simp\<close>
          th1) th2) th3
      end
  | _ => raise CTERM ("mult_num_conv", [m, n]));


(* numerals of a given type: lemmas are instantiated to the type once, then their schematic
   variables ?m and ?n (of type num) at each call *)

val m_var = (("m", 0), \<^typ>\<open>num\<close>);
val n_var = (("n", 0), \<^typ>\<open>num\<close>);
fun inst_m m = Thm.instantiate (TVars.empty, Vars.make1 (m_var, m));
fun inst_n n = Thm.instantiate (TVars.empty, Vars.make1 (n_var, n));
fun inst_mn m n = Thm.instantiate (TVars.empty, Vars.make2 (m_var, m) (n_var, n));

val r_var = (("r", 0), \<^typ>\<open>num\<close>);
fun inst_mr m r = Thm.instantiate (TVars.empty, Vars.make2 (m_var, m) (r_var, r));
fun inst_nr n r = Thm.instantiate (TVars.empty, Vars.make2 (n_var, n) (r_var, r));
fun inst_mnr m n r = Thm.instantiate (TVars.empty, Vars.make3 (m_var, m) (n_var, n) (r_var, r));

val num_One = \<^cterm>\<open>Num.One\<close>;
val num_Bit0 = \<^cterm>\<open>Num.Bit0\<close>;
val num_Bit1 = \<^cterm>\<open>Num.Bit1\<close>;

local

(* the binary numbers 1, ..., 127, sharing their common parts *)
val small_nums =
  let
    fun append_bit n ns = Thm.apply num_Bit0 n :: Thm.apply num_Bit1 n :: ns;
    (* the numbers ns, followed by their extensions by 1, ..., i bits *)
    fun extend 0 ns = ns
      | extend i ns = ns @ extend (i - 1) (fold_rev append_bit ns []);
  in Vector.fromList (extend 6 [num_One]) end;

in

(* the binary number of a positive integer k; recursion depth logarithmic in k *)
fun mk_num k =
  if k <= Vector.length small_nums then
    Vector.sub (small_nums, k - 1)
  else
    Thm.apply (if k mod 2 = 0 then num_Bit0 else num_Bit1) (mk_num (k div 2));

end;

(* numerals in normal form of a given type: 0, 1 and numeral n for k >= 0, and also - 1 and
   - numeral n for k < 0; the most frequent numerals 0, ..., 31 are constructed only once *)

fun mk_number a =
  let
    val zero = \<^instantiate>\<open>'a = a in cterm \<open>0::'a::semiring_1\<close>\<close>;
    val one = \<^instantiate>\<open>'a = a in cterm \<open>1::'a::semiring_1\<close>\<close>;
    val numeral = \<^instantiate>\<open>'a = a in cterm \<open>numeral::num \<Rightarrow> 'a::semiring_1\<close>\<close>;
    fun mk k = Thm.apply numeral (mk_num k);
    val small_numbers = Vector.tabulate (32, fn 0 => zero | 1 => one | k => mk k);
  in
    fn k =>
      if k < Vector.length small_numbers then
        Vector.sub (small_numbers, k)
      else
        mk k
  end;

fun mk_neg_number a =
  let
    val mk = mk_number a;
    val uminus = \<^instantiate>\<open>'a = a in cterm \<open>uminus::'a::ring_1 \<Rightarrow> 'a\<close>\<close>;
  in fn k => if k < 0 then Thm.apply uminus (mk (~ k)) else mk k end;

fun value ct = snd (HOLogic.dest_number (Thm.term_of ct));


(* comparison of 0, 1 and numeral n *)

fun le_conv a =
  let
    val zero_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) \<le> 0 \<equiv> True\<close> by simp\<close>;
    val zero_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) \<le> 1 \<equiv> True\<close> by simp\<close>;
    val zero_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(0::'a::linordered_semidom) \<le> numeral n \<equiv> True\<close> by simp\<close>;
    val one_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) \<le> 0 \<equiv> False\<close> by simp\<close>;
    val one_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) \<le> 1 \<equiv> True\<close> by simp\<close>;
    val one_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(1::'a::linordered_semidom) \<le> numeral n \<equiv> True\<close> by simp\<close>;
    val numeral_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (0::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (1::'a::linordered_semidom) \<equiv> m \<le> Num.One\<close> by simp\<close>;
    val numeral_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (numeral n::'a::linordered_semidom) \<equiv> m \<le> n\<close> by simp\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => zero_le_zero
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>one_class.one _\<close>) => zero_le_one
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) zero_le_numeral
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => one_le_zero
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>one_class.one _\<close>) => one_le_one
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) one_le_numeral
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_le_zero
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>one_class.one _\<close>) =>
          let val m = Thm.dest_arg m in
            le_num (inst_m m numeral_le_one) m num_One
          end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val m = Thm.dest_arg m and n = Thm.dest_arg n in
            le_num (inst_mn m n numeral_le_numeral) m n
          end
      | _ => raise CTERM ("le_conv", [m, n]))
  end;

fun less_conv a =
  let
    val zero_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) < 0 \<equiv> False\<close> by simp\<close>;
    val zero_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::linordered_semidom) < 1 \<equiv> True\<close> by simp\<close>;
    val zero_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(0::'a::linordered_semidom) < numeral n \<equiv> True\<close> by simp\<close>;
    val one_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) < 0 \<equiv> False\<close> by simp\<close>;
    val one_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::linordered_semidom) < 1 \<equiv> False\<close> by simp\<close>;
    val one_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>(1::'a::linordered_semidom) < numeral n \<equiv> Num.One < n\<close> by simp\<close>;
    val numeral_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (0::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (1::'a::linordered_semidom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (numeral n::'a::linordered_semidom) \<equiv> m < n\<close> by simp\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => zero_less_zero
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>one_class.one _\<close>) => zero_less_one
      | (\<^Const_>\<open>zero_class.zero _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          inst_n (Thm.dest_arg n) zero_less_numeral
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) => one_less_zero
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>one_class.one _\<close>) => one_less_one
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val n = Thm.dest_arg n in
            less_num (inst_n n one_less_numeral) num_One n
          end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>zero_class.zero _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_less_zero
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>one_class.one _\<close>) =>
          inst_m (Thm.dest_arg m) numeral_less_one
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let val m = Thm.dest_arg m and n = Thm.dest_arg n in
            less_num (inst_mn m n numeral_less_numeral) m n
          end
      | _ => raise CTERM ("less_conv", [m, n]))
  end;

(* comparison of 0, 1, numeral n, - 1 and - numeral n *)

fun le_neg_conv a =
  let
    val le = le_conv a;
    val minus_one_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (- 1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 \<le> (- numeral n::'a::linordered_idom) \<equiv> n \<le> Num.One\<close> by simp\<close>;
    val minus_one_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 \<le> (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 \<le> (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (- 1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (- numeral n::'a::linordered_idom) \<equiv> n \<le> m\<close> by simp\<close>;
    val minus_numeral_le_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_le_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m \<le> (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val zero_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>0 \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>1 \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val zero_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>1 \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_le_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m \<le> (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;

    fun minus_one_le n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => minus_one_le_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            le_num (inst_n n minus_one_le_minus_numeral) n num_One
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => minus_one_le_zero
      | \<^Const_>\<open>one_class.one _\<close> => minus_one_le_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_n (Thm.dest_arg n) minus_one_le_numeral
      | _ => raise CTERM ("le_neg_conv", [n]));

    fun minus_numeral_le m n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => inst_m m minus_numeral_le_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            le_num (inst_mn m n minus_numeral_le_minus_numeral) n m
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => inst_m m minus_numeral_le_zero
      | \<^Const_>\<open>one_class.one _\<close> => inst_m m minus_numeral_le_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn m (Thm.dest_arg n) minus_numeral_le_numeral
      | _ => raise CTERM ("le_neg_conv", [n]));

    fun le_minus_one m =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_le_minus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_le_minus_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_m (Thm.dest_arg m) numeral_le_minus_one
      | _ => raise CTERM ("le_neg_conv", [m]));

    fun le_minus_numeral m n =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => inst_n n zero_le_minus_numeral
      | \<^Const_>\<open>one_class.one _\<close> => inst_n n one_le_minus_numeral
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn (Thm.dest_arg m) n numeral_le_minus_numeral
      | _ => raise CTERM ("le_neg_conv", [m]));
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>, _) => minus_one_le n
      | (\<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>, _) =>
          minus_numeral_le (Thm.dest_arg (Thm.dest_arg m)) n
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>) => le_minus_one m
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>) =>
          le_minus_numeral m (Thm.dest_arg (Thm.dest_arg n))
      | _ => le m n)
  end;

fun less_neg_conv a =
  let
    val less = less_conv a;
    val minus_one_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val minus_one_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val minus_one_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_less_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>- 1 < (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_one_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- 1 < (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (- 1::'a::linordered_idom) \<equiv> Num.One < m\<close> by simp\<close>;
    val minus_numeral_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (- numeral n::'a::linordered_idom) \<equiv> n < m\<close> by simp\<close>;
    val minus_numeral_less_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (0::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (1::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val minus_numeral_less_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>- numeral m < (numeral n::'a::linordered_idom) \<equiv> True\<close> by simp\<close>;
    val zero_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>0 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>1 < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_minus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (- 1::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val zero_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val one_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>1 < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;
    val numeral_less_minus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral m < (- numeral n::'a::linordered_idom) \<equiv> False\<close> by simp\<close>;

    fun minus_one_less n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> => minus_one_less_minus_one
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          inst_n (Thm.dest_arg (Thm.dest_arg n)) minus_one_less_minus_numeral
      | \<^Const_>\<open>zero_class.zero _\<close> => minus_one_less_zero
      | \<^Const_>\<open>one_class.one _\<close> => minus_one_less_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_n (Thm.dest_arg n) minus_one_less_numeral
      | _ => raise CTERM ("less_neg_conv", [n]));

    fun minus_numeral_less m n =
      (case Thm.term_of n of
        \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close> =>
          less_num (inst_m m minus_numeral_less_minus_one) num_One m
      | \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close> =>
          let val n = Thm.dest_arg (Thm.dest_arg n) in
            less_num (inst_mn m n minus_numeral_less_minus_numeral) n m
          end
      | \<^Const_>\<open>zero_class.zero _\<close> => inst_m m minus_numeral_less_zero
      | \<^Const_>\<open>one_class.one _\<close> => inst_m m minus_numeral_less_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn m (Thm.dest_arg n) minus_numeral_less_numeral
      | _ => raise CTERM ("less_neg_conv", [n]));

    fun less_minus_one m =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_less_minus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_less_minus_one
      | \<^Const_>\<open>numeral _ for _\<close> => inst_m (Thm.dest_arg m) numeral_less_minus_one
      | _ => raise CTERM ("less_neg_conv", [m]));

    fun less_minus_numeral m n =
      (case Thm.term_of m of
        \<^Const_>\<open>zero_class.zero _\<close> => inst_n n zero_less_minus_numeral
      | \<^Const_>\<open>one_class.one _\<close> => inst_n n one_less_minus_numeral
      | \<^Const_>\<open>numeral _ for _\<close> => inst_mn (Thm.dest_arg m) n numeral_less_minus_numeral
      | _ => raise CTERM ("less_neg_conv", [m]));
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>, _) => minus_one_less n
      | (\<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>, _) =>
          minus_numeral_less (Thm.dest_arg (Thm.dest_arg m)) n
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>one_class.one _\<close>\<close>) => less_minus_one m
      | (_, \<^Const_>\<open>uminus _ for \<^Const_>\<open>numeral _ for _\<close>\<close>) =>
          less_minus_numeral m (Thm.dest_arg (Thm.dest_arg n))
      | _ => less m n)
  end;

(* successor of 0, 1 and numeral n *)

fun plus1_conv a =
  let
    val zero_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(0::'a::semiring_1) + 1 \<equiv> 1\<close> by simp\<close>;
    val one_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::semiring_1) + 1 \<equiv> numeral (Num.Bit0 Num.One)\<close> by simp\<close>;
    val bit0_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>numeral (Num.Bit0 n) + 1 \<equiv> (numeral (Num.Bit1 n)::'a::semiring_1)\<close>
          by (simp only: numeral_inc [symmetric] inc.simps)\<close>;
    val bit1_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic)
          \<open>Num.inc n \<equiv> m \<Longrightarrow> numeral (Num.Bit1 n) + 1 \<equiv> (numeral (Num.Bit0 m)::'a::semiring_1)\<close>
          by (simp only: numeral_inc [symmetric] inc.simps)\<close>;
  in
    fn n =>
      (case Thm.term_of n of
        \<^Const_>\<open>zero_class.zero _\<close> => zero_plus_one
      | \<^Const_>\<open>one_class.one _\<close> => one_plus_one
      | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.Bit0 for _\<close>\<close> =>
          inst_n (Thm.dest_arg (Thm.dest_arg n)) bit0_plus_one
      | \<^Const_>\<open>numeral _ for \<^Const_>\<open>Num.Bit1 for _\<close>\<close> =>
          let
            val n = Thm.dest_arg (Thm.dest_arg n);
            val th = inc_conv n;
          in Thm.implies_elim (inst_mn (Thm.rhs_of th) n bit1_plus_one) th end
      | _ => raise CTERM ("plus1_conv", [n]))
  end;

(* sum of 0, 1 and numeral n *)

fun plus_conv a =
  let
    val x_var = (("x", 0), Thm.typ_of a);
    fun inst_x x = Thm.instantiate (TVars.empty, Vars.make1 (x_var, x));
    val zero_plus =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 + x \<equiv> (x::'a::semiring_1)\<close> by simp\<close>;
    val plus_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x + 0 \<equiv> (x::'a::semiring_1)\<close> by simp\<close>;
    val one_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma \<open>(1::'a::semiring_1) + 1 \<equiv> numeral (Num.Bit0 Num.One)\<close> by simp\<close>;
    val one_plus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>Num.inc n \<equiv> r \<Longrightarrow> 1 + numeral n \<equiv> (numeral r::'a::semiring_1)\<close>
          by (simp add: add_One_commute add_One)\<close>;
    val numeral_plus_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>Num.inc m \<equiv> r \<Longrightarrow> numeral m + 1 \<equiv> (numeral r::'a::semiring_1)\<close>
          by (simp add: add_One)\<close>;
    val numeral_plus_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>m + n \<equiv> r \<Longrightarrow> numeral m + numeral n \<equiv> (numeral r::'a::semiring_1)\<close>
          by (simp only: numeral_add [symmetric])\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, _) => inst_x n zero_plus
      | (_, \<^Const_>\<open>zero_class.zero _\<close>) => inst_x m plus_zero
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>one_class.one _\<close>) => one_plus_one
      | (\<^Const_>\<open>one_class.one _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let
            val n = Thm.dest_arg n;
            val th = inc_conv n;
          in Thm.implies_elim (inst_nr n (Thm.rhs_of th) one_plus_numeral) th end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>one_class.one _\<close>) =>
          let
            val m = Thm.dest_arg m;
            val th = inc_conv m;
          in Thm.implies_elim (inst_mr m (Thm.rhs_of th) numeral_plus_one) th end
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let
            val m = Thm.dest_arg m and n = Thm.dest_arg n;
            val th = add_num_conv m n;
          in Thm.implies_elim (inst_mnr m n (Thm.rhs_of th) numeral_plus_numeral) th end
      | _ => raise CTERM ("plus_conv", [m, n]))
  end;

(* sum of 0, 1, numeral n, - 1 and - numeral n: with different signs, the result z is computed
   first, and then justified by the sum of nonnegative numerals x + z == y *)

fun plus_neg_conv mk a =
  let
    val plus = plus_conv a;
    val T = Thm.typ_of a;
    val x_var = (("x", 0), T);
    val y_var = (("y", 0), T);
    val z_var = (("z", 0), T);
    fun inst_xyz x y z =
      Thm.instantiate (TVars.empty, Vars.make3 (x_var, x) (y_var, y) (z_var, z));

    val minus_plus_minus =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x + y \<equiv> z \<Longrightarrow> - x + - y \<equiv> (- z::'a::ring_1)\<close>
          by (unfold atomize_eq) (auto simp: algebra_simps)\<close>;
    val plus_minus_nonneg =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>y + z \<equiv> x \<Longrightarrow> x + - y \<equiv> (z::'a::ring_1)\<close>
          by (unfold atomize_eq) (auto simp: algebra_simps)\<close>;
    val plus_minus_neg =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x + z \<equiv> y \<Longrightarrow> x + - y \<equiv> (- z::'a::ring_1)\<close>
          by (unfold atomize_eq) (auto simp: algebra_simps)\<close>;
    val minus_plus_nonneg =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x + z \<equiv> y \<Longrightarrow> - x + y \<equiv> (z::'a::ring_1)\<close>
          by (unfold atomize_eq) (auto simp: algebra_simps)\<close>;
    val minus_plus_neg =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>y + z \<equiv> x \<Longrightarrow> - x + y \<equiv> (- z::'a::ring_1)\<close>
          by (unfold atomize_eq) (auto simp: algebra_simps)\<close>;

    fun derive rule x y z th = Thm.implies_elim (inst_xyz x y z rule) th;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>uminus _ for _\<close>, \<^Const_>\<open>uminus _ for _\<close>) =>
          let
            val x = Thm.dest_arg m and y = Thm.dest_arg n;
            val th = plus x y;
          in derive minus_plus_minus x y (Thm.rhs_of th) th end
      | (_, \<^Const_>\<open>uminus _ for _\<close>) =>
          let
            val y = Thm.dest_arg n;
            val d = value m - value y;
          in
            if d >= 0 then
              let val z = mk d in derive plus_minus_nonneg m y z (plus y z) end
            else
              let val z = mk (~ d) in derive plus_minus_neg m y z (plus m z) end
          end
      | (\<^Const_>\<open>uminus _ for _\<close>, _) =>
          let
            val x = Thm.dest_arg m;
            val d = value n - value x;
          in
            if d >= 0 then
              let val z = mk d in derive minus_plus_nonneg x n z (plus x z) end
            else
              let val z = mk (~ d) in derive minus_plus_neg x n z (plus n z) end
          end
      | _ => plus m n)
  end;


(* product of 0, 1 and numeral n *)

fun times_conv a =
  let
    val x_var = (("x", 0), Thm.typ_of a);
    fun inst_x x = Thm.instantiate (TVars.empty, Vars.make1 (x_var, x));
    val zero_times =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>0 * x \<equiv> (0::'a::semiring_1)\<close> by simp\<close>;
    val times_zero =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x * 0 \<equiv> (0::'a::semiring_1)\<close> by simp\<close>;
    val one_times =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>1 * x \<equiv> (x::'a::semiring_1)\<close> by simp\<close>;
    val times_one =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x * 1 \<equiv> (x::'a::semiring_1)\<close> by simp\<close>;
    val numeral_times_numeral =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>m * n \<equiv> r \<Longrightarrow> numeral m * numeral n \<equiv> (numeral r::'a::semiring_1)\<close>
          by (simp only: numeral_mult [symmetric])\<close>;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, _) => inst_x n zero_times
      | (_, \<^Const_>\<open>zero_class.zero _\<close>) => inst_x m times_zero
      | (\<^Const_>\<open>one_class.one _\<close>, _) => inst_x n one_times
      | (_, \<^Const_>\<open>one_class.one _\<close>) => inst_x m times_one
      | (\<^Const_>\<open>numeral _ for _\<close>, \<^Const_>\<open>numeral _ for _\<close>) =>
          let
            val m = Thm.dest_arg m and n = Thm.dest_arg n;
            val th = mult_num_conv m n;
          in Thm.implies_elim (inst_mnr m n (Thm.rhs_of th) numeral_times_numeral) th end
      | _ => raise CTERM ("times_conv", [m, n]))
  end;

(* product of 0, 1, numeral n, - 1 and - numeral n: the signs are moved out of the product of the
   nonnegative numerals *)

fun times_neg_conv a =
  let
    val times = times_conv a;
    val T = Thm.typ_of a;
    val x_var = (("x", 0), T);
    val y_var = (("y", 0), T);
    val z_var = (("z", 0), T);
    fun inst_xyz x y z =
      Thm.instantiate (TVars.empty, Vars.make3 (x_var, x) (y_var, y) (z_var, z));
    val minus_times_minus =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x * y \<equiv> z \<Longrightarrow> - x * - y \<equiv> (z::'a::ring_1)\<close> by simp\<close>;
    val times_minus =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x * y \<equiv> z \<Longrightarrow> x * - y \<equiv> (- z::'a::ring_1)\<close> by simp\<close>;
    val minus_times =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x * y \<equiv> z \<Longrightarrow> - x * y \<equiv> (- z::'a::ring_1)\<close> by simp\<close>;
    fun derive rule x y th = Thm.implies_elim (inst_xyz x y (Thm.rhs_of th) rule) th;
  in
    fn m => fn n =>
      (case (Thm.term_of m, Thm.term_of n) of
        (\<^Const_>\<open>zero_class.zero _\<close>, _) => times m n
      | (_, \<^Const_>\<open>zero_class.zero _\<close>) => times m n
      | (\<^Const_>\<open>uminus _ for _\<close>, \<^Const_>\<open>uminus _ for _\<close>) =>
          let val x = Thm.dest_arg m and y = Thm.dest_arg n
          in derive minus_times_minus x y (times x y) end
      | (_, \<^Const_>\<open>uminus _ for _\<close>) =>
          let val y = Thm.dest_arg n in derive times_minus m y (times m y) end
      | (\<^Const_>\<open>uminus _ for _\<close>, _) =>
          let val x = Thm.dest_arg m in derive minus_times x n (times x n) end
      | _ => times m n)
  end;


(* equality of numerals: decided by syntactic equality of the normal forms, otherwise by m < n or
   n < m *)

fun gen_eq_conv less a =
  let
    val T = Thm.typ_of a;
    val x_var = (("x", 0), T);
    val y_var = (("y", 0), T);
    fun inst_x x = Thm.instantiate (TVars.empty, Vars.make1 (x_var, x));
    fun inst_xy x y = Thm.instantiate (TVars.empty, Vars.make2 (x_var, x) (y_var, y));
    val eq_refl =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x = x \<equiv> True\<close> for x :: \<open>'a::linorder\<close> by simp\<close>;
    val less_neq =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>x < y \<equiv> True \<Longrightarrow> x = y \<equiv> False\<close> for x y :: \<open>'a::linorder\<close>
          by (unfold atomize_eq) auto\<close>;
    val greater_neq =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>y < x \<equiv> True \<Longrightarrow> x = y \<equiv> False\<close> for x y :: \<open>'a::linorder\<close>
          by (unfold atomize_eq) auto\<close>;
  in
    fn m => fn n =>
      if Thm.term_of m aconv Thm.term_of n then
        inst_x m eq_refl
      else if value m < value n then
        Thm.implies_elim (inst_xy m n less_neq) (less m n)
      else
        Thm.implies_elim (inst_xy m n greater_neq) (less n m)
  end;

(* equality of 0, 1 and numeral n *)
fun eq_conv a = gen_eq_conv (less_conv a) a;

(* equality of 0, 1, numeral n, - 1 and - numeral n *)
fun eq_neg_conv a = gen_eq_conv (less_neg_conv a) a;


(* divisibility of numerals by d > 0 in discretely ordered semirings: the quotient q and the
   remainder r are computed first, and then justified by d * q + r = n and 0 <= r < d *)

fun gen_dvd_conv times plus less mk a =
  let
    val T = Thm.typ_of a;
    val d_var = (("d", 0), T);
    val q_var = (("q", 0), T);
    val p_var = (("p", 0), T);
    val r_var = (("r", 0), T);
    val n_var = (("n", 0), T);
    fun inst_dqn d q n = Thm.instantiate (TVars.empty, Vars.make3 (d_var, d) (q_var, q) (n_var, n));
    fun inst_dqprn d q p r n =
      Thm.instantiate (TVars.empty,
        Vars.build (fold Vars.add [(d_var, d), (q_var, q), (p_var, p), (r_var, r), (n_var, n)]));
    val dvd_true =
      \<^instantiate>\<open>'a = a in
        lemma (schematic) \<open>d * q \<equiv> n \<Longrightarrow> d dvd n \<equiv> True\<close> for d q n :: \<open>'a::comm_semiring_1\<close>
          by (unfold atomize_eq) auto\<close>;
    val dvd_false =
      \<^instantiate>\<open>'a = a in
        lemma (schematic)
          \<open>d * q \<equiv> p \<Longrightarrow> p + r \<equiv> n \<Longrightarrow> 0 < r \<equiv> True \<Longrightarrow> r < d \<equiv> True \<Longrightarrow> d dvd n \<equiv> False\<close>
          for d q p r n :: \<open>'a::discrete_linordered_semidom\<close>
          by (unfold atomize_eq) (auto simp: not_dvd_mult_add_less)\<close>;
    val zero = mk 0;
  in
    fn d => fn n =>
      let
        val k = value d;
        val () = if k <= 0 then raise CTERM ("dvd_conv", [d, n]) else ();
        val (i, j) = Integer.div_mod (value n) k;
        val q = mk i;
        val th1 = times d q;
      in
        if j = 0 then
          Thm.implies_elim (inst_dqn d q n dvd_true) th1
        else
          let
            val p = Thm.rhs_of th1;
            val r = mk j;
          in
            fold (fn th => fn rule => Thm.implies_elim rule th)
              [th1, plus p r, less zero r, less r d] (inst_dqprn d q p r n dvd_false)
          end
      end
  end;

(* divisibility of 0, 1 and numeral n by 1 and numeral d *)
fun dvd_conv a = gen_dvd_conv (times_conv a) (plus_conv a) (less_conv a) (mk_number a) a;

(* divisibility of 0, 1, numeral n, - 1 and - numeral n by 1 and numeral d *)
fun dvd_neg_conv mk a =
  gen_dvd_conv (times_neg_conv a) (plus_neg_conv mk a) (less_neg_conv a) mk a;


(* tests *)

val () =
  let
    val le = le_conv \<^ctyp>\<open>nat\<close>;
    val lt = less_conv \<^ctyp>\<open>nat\<close>;
    val p1 = plus1_conv \<^ctyp>\<open>nat\<close>;
    val p = plus_conv \<^ctyp>\<open>nat\<close>;
    val mk = mk_neg_number \<^ctyp>\<open>'a::ring_1\<close>;
    val pn = plus_neg_conv mk \<^ctyp>\<open>'a::ring_1\<close>;
    val t = times_conv \<^ctyp>\<open>nat\<close>;
    val tn = times_neg_conv \<^ctyp>\<open>'a::ring_1\<close>;
    val e = eq_conv \<^ctyp>\<open>nat\<close>;
    val en = eq_neg_conv \<^ctyp>\<open>'a::linordered_idom\<close>;
    val d = dvd_conv \<^ctyp>\<open>nat\<close>;
    val dn =
      let val a = \<^ctyp>\<open>'a::{discrete_linordered_semidom, linordered_idom}\<close>
      in dvd_neg_conv (mk_neg_number a) a end;
    fun mk_ok k = Thm.term_of (mk k) aconv HOLogic.mk_number \<^typ>\<open>'a::ring_1\<close> k;
    fun le_proves m n prop = Thm.prop_of (le m n) aconv prop;
    fun lt_proves m n prop = Thm.prop_of (lt m n) aconv prop;
    fun p1_proves n prop = Thm.prop_of (p1 n) aconv prop;
    fun p_proves m n prop = Thm.prop_of (p m n) aconv prop;
    fun pn_proves m n prop = Thm.prop_of (pn m n) aconv prop;
    fun t_proves m n prop = Thm.prop_of (t m n) aconv prop;
    fun tn_proves m n prop = Thm.prop_of (tn m n) aconv prop;
    fun e_proves m n prop = Thm.prop_of (e m n) aconv prop;
    fun en_proves m n prop = Thm.prop_of (en m n) aconv prop;
    fun d_proves m n prop = Thm.prop_of (d m n) aconv prop;
    fun dn_proves m n prop = Thm.prop_of (dn m n) aconv prop;
  in
    (* Construction of 0, 1 and numerals, inside and outside of the table of mk_num *)
    \<^assert> (forall mk_ok [0, 1, 2, 5, 31, 32, 64, 127, 128, 255, 256, 1000, ~ 1, ~ 6, ~ 127, ~ 128]);

    (* Comparison of numerals that differ only in their lowest bit *)
    (* 6 (110 in binary) and 7 (111 in binary):
       7 <= 6 switches from <= to < and
       6 < 7 from < to <= before comparing 11 with 11 *)
    \<^assert> (le_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) \<le> 6 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) \<le> 7 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) \<le> 6 \<equiv> False\<close>);
    \<^assert> (le_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) \<le> 7 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) < 6 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) < 7 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) < 6 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) < 7 \<equiv> False\<close>);

    (* Comparison of 1 with numerals ending in a 0 bit and in a 1 bit *)
    (* 2 (10 in binary) and 3 (11 in binary) *)
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) \<le> 1 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>2::nat\<close> \<^prop>\<open>(1::nat) \<le> 2 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>2::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(2::nat) \<le> 1 \<equiv> False\<close>);
    \<^assert> (le_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>3::nat\<close> \<^prop>\<open>(1::nat) \<le> 3 \<equiv> True\<close>);
    \<^assert> (le_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(3::nat) \<le> 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) < 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>2::nat\<close> \<^prop>\<open>(1::nat) < 2 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>2::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(2::nat) < 1 \<equiv> False\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>3::nat\<close> \<^prop>\<open>(1::nat) < 3 \<equiv> True\<close>);
    \<^assert> (lt_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(3::nat) < 1 \<equiv> False\<close>);

    (* Successor of 0, 1, and numerals without and with carry *)
    (* 6 (110 in binary) does not carry and
       7 (111 in binary) carries through all bits, the worst case of inc_conv *)
    \<^assert> (p1_proves \<^cterm>\<open>0::nat\<close> \<^prop>\<open>(0::nat) + 1 \<equiv> 1\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) + 1 \<equiv> 2\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) + 1 \<equiv> 7\<close>);
    \<^assert> (p1_proves \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) + 1 \<equiv> 8\<close>);

    (* Sums of 0, 1 and numerals, without and with carry *)
    (* 6 + 7 (110 + 111 in binary) carries only from the second bit on,
       7 + 7 (111 + 111) carries through all bits, and
       1 + 7 and 7 + 1 carry through all bits of the longer number *)
    \<^assert> (p_proves \<^cterm>\<open>0::nat\<close> \<^cterm>\<open>5::nat\<close> \<^prop>\<open>(0::nat) + 5 \<equiv> 5\<close>);
    \<^assert> (p_proves \<^cterm>\<open>5::nat\<close> \<^cterm>\<open>0::nat\<close> \<^prop>\<open>(5::nat) + 0 \<equiv> 5\<close>);
    \<^assert> (p_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(1::nat) + 1 \<equiv> 2\<close>);
    \<^assert> (p_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(1::nat) + 7 \<equiv> 8\<close>);
    \<^assert> (p_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(7::nat) + 1 \<equiv> 8\<close>);
    \<^assert> (p_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) + 7 \<equiv> 13\<close>);
    \<^assert> (p_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) + 7 \<equiv> 14\<close>);
    \<^assert> (p_proves \<^cterm>\<open>2::nat\<close> \<^cterm>\<open>13::nat\<close> \<^prop>\<open>(2::nat) + 13 \<equiv> 15\<close>);

    (* Sums with negative numerals: same and different signs, with results of either sign and 0 *)
    \<^assert> (pn_proves \<^cterm>\<open>- 3::'a::ring_1\<close> \<^cterm>\<open>- 4::'a::ring_1\<close> \<^prop>\<open>- 3 + - 4 \<equiv> - (7::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>- 1::'a::ring_1\<close> \<^cterm>\<open>- 1::'a::ring_1\<close> \<^prop>\<open>- 1 + - 1 \<equiv> - (2::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>7::'a::ring_1\<close> \<^cterm>\<open>- 3::'a::ring_1\<close> \<^prop>\<open>7 + - 3 \<equiv> (4::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>3::'a::ring_1\<close> \<^cterm>\<open>- 7::'a::ring_1\<close> \<^prop>\<open>3 + - 7 \<equiv> - (4::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>3::'a::ring_1\<close> \<^cterm>\<open>- 3::'a::ring_1\<close> \<^prop>\<open>3 + - 3 \<equiv> (0::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>2::'a::ring_1\<close> \<^cterm>\<open>- 1::'a::ring_1\<close> \<^prop>\<open>2 + - 1 \<equiv> (1::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>0::'a::ring_1\<close> \<^cterm>\<open>- 1::'a::ring_1\<close> \<^prop>\<open>0 + - 1 \<equiv> - (1::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>- 3::'a::ring_1\<close> \<^cterm>\<open>7::'a::ring_1\<close> \<^prop>\<open>- 3 + 7 \<equiv> (4::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>- 7::'a::ring_1\<close> \<^cterm>\<open>3::'a::ring_1\<close> \<^prop>\<open>- 7 + 3 \<equiv> - (4::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>- 1::'a::ring_1\<close> \<^cterm>\<open>1::'a::ring_1\<close> \<^prop>\<open>- 1 + 1 \<equiv> (0::'a::ring_1)\<close>);
    \<^assert> (pn_proves \<^cterm>\<open>- 2::'a::ring_1\<close> \<^cterm>\<open>0::'a::ring_1\<close> \<^prop>\<open>- 2 + 0 \<equiv> - (2::'a::ring_1)\<close>);

    (* Products of 0, 1 and numerals, for all combinations of lowest bits *)
    (* 6 * 6 (110 * 110 in binary) has two 0 bits,
       6 * 7 and 7 * 6 one 0 bit and one 1 bit, and
       7 * 7 and 13 * 11 two 1 bits, which need additions *)
    \<^assert> (t_proves \<^cterm>\<open>0::nat\<close> \<^cterm>\<open>5::nat\<close> \<^prop>\<open>(0::nat) * 5 \<equiv> 0\<close>);
    \<^assert> (t_proves \<^cterm>\<open>5::nat\<close> \<^cterm>\<open>0::nat\<close> \<^prop>\<open>(5::nat) * 0 \<equiv> 0\<close>);
    \<^assert> (t_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(1::nat) * 7 \<equiv> 7\<close>);
    \<^assert> (t_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(7::nat) * 1 \<equiv> 7\<close>);
    \<^assert> (t_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) * 6 \<equiv> 36\<close>);
    \<^assert> (t_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) * 7 \<equiv> 42\<close>);
    \<^assert> (t_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) * 6 \<equiv> 42\<close>);
    \<^assert> (t_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(7::nat) * 7 \<equiv> 49\<close>);
    \<^assert> (t_proves \<^cterm>\<open>13::nat\<close> \<^cterm>\<open>11::nat\<close> \<^prop>\<open>(13::nat) * 11 \<equiv> 143\<close>);

    (* Products with negative numerals: all combinations of signs, with - 1 and 0 *)
    \<^assert> (tn_proves \<^cterm>\<open>- 3::'a::ring_1\<close> \<^cterm>\<open>- 4::'a::ring_1\<close> \<^prop>\<open>- 3 * - 4 \<equiv> (12::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>3::'a::ring_1\<close> \<^cterm>\<open>- 4::'a::ring_1\<close> \<^prop>\<open>3 * - 4 \<equiv> - (12::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>- 3::'a::ring_1\<close> \<^cterm>\<open>4::'a::ring_1\<close> \<^prop>\<open>- 3 * 4 \<equiv> - (12::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>- 1::'a::ring_1\<close> \<^cterm>\<open>- 1::'a::ring_1\<close> \<^prop>\<open>- 1 * - 1 \<equiv> (1::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>- 1::'a::ring_1\<close> \<^cterm>\<open>5::'a::ring_1\<close> \<^prop>\<open>- 1 * 5 \<equiv> - (5::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>0::'a::ring_1\<close> \<^cterm>\<open>- 3::'a::ring_1\<close> \<^prop>\<open>0 * - 3 \<equiv> (0::'a::ring_1)\<close>);
    \<^assert> (tn_proves \<^cterm>\<open>- 3::'a::ring_1\<close> \<^cterm>\<open>0::'a::ring_1\<close> \<^prop>\<open>- 3 * 0 \<equiv> (0::'a::ring_1)\<close>);

    (* Equalities: equal numerals, and different numerals in both orders, with 0 and 1 *)
    \<^assert> (e_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(6::nat) = 6 \<equiv> True\<close>);
    \<^assert> (e_proves \<^cterm>\<open>6::nat\<close> \<^cterm>\<open>7::nat\<close> \<^prop>\<open>(6::nat) = 7 \<equiv> False\<close>);
    \<^assert> (e_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>6::nat\<close> \<^prop>\<open>(7::nat) = 6 \<equiv> False\<close>);
    \<^assert> (e_proves \<^cterm>\<open>0::nat\<close> \<^cterm>\<open>1::nat\<close> \<^prop>\<open>(0::nat) = 1 \<equiv> False\<close>);

    (* Equalities with negative numerals: equal, and of the same and of different signs *)
    \<^assert> (en_proves \<^cterm>\<open>- 3::'a::linordered_idom\<close> \<^cterm>\<open>- 3::'a::linordered_idom\<close>
      \<^prop>\<open>- 3 = - (3::'a::linordered_idom) \<equiv> True\<close>);
    \<^assert> (en_proves \<^cterm>\<open>- 3::'a::linordered_idom\<close> \<^cterm>\<open>- 4::'a::linordered_idom\<close>
      \<^prop>\<open>- 3 = - (4::'a::linordered_idom) \<equiv> False\<close>);
    \<^assert> (en_proves \<^cterm>\<open>1::'a::linordered_idom\<close> \<^cterm>\<open>- 1::'a::linordered_idom\<close>
      \<^prop>\<open>1 = - (1::'a::linordered_idom) \<equiv> False\<close>);

    (* Divisibilities: with remainder 0 (also of 0 and by 1) and with a positive remainder (also
       with quotient 0) *)
    \<^assert> (d_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>12::nat\<close> \<^prop>\<open>(3::nat) dvd 12 \<equiv> True\<close>);
    \<^assert> (d_proves \<^cterm>\<open>7::nat\<close> \<^cterm>\<open>0::nat\<close> \<^prop>\<open>(7::nat) dvd 0 \<equiv> True\<close>);
    \<^assert> (d_proves \<^cterm>\<open>1::nat\<close> \<^cterm>\<open>5::nat\<close> \<^prop>\<open>(1::nat) dvd 5 \<equiv> True\<close>);
    \<^assert> (d_proves \<^cterm>\<open>3::nat\<close> \<^cterm>\<open>13::nat\<close> \<^prop>\<open>(3::nat) dvd 13 \<equiv> False\<close>);
    \<^assert> (d_proves \<^cterm>\<open>5::nat\<close> \<^cterm>\<open>3::nat\<close> \<^prop>\<open>(5::nat) dvd 3 \<equiv> False\<close>);

    (* Divisibilities of negative numerals: with remainder 0 and with a positive remainder, where
       the quotient is rounded down (- 13 = 3 * - 5 + 2 and - 1 = 2 * - 1 + 1) *)
    \<^assert> (dn_proves \<^cterm>\<open>3::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^cterm>\<open>- 12::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^prop>\<open>3 dvd - (12::'a::{discrete_linordered_semidom, linordered_idom}) \<equiv> True\<close>);
    \<^assert> (dn_proves \<^cterm>\<open>3::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^cterm>\<open>- 13::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^prop>\<open>3 dvd - (13::'a::{discrete_linordered_semidom, linordered_idom}) \<equiv> False\<close>);
    \<^assert> (dn_proves \<^cterm>\<open>2::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^cterm>\<open>- 1::'a::{discrete_linordered_semidom, linordered_idom}\<close>
      \<^prop>\<open>2 dvd - (1::'a::{discrete_linordered_semidom, linordered_idom}) \<equiv> False\<close>)
  end;

end;
