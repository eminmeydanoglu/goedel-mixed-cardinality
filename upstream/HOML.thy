(*<*)
(* HOML.thy -- Shallow semantical embedding of higher-order modal logic in HOL.

   Part of the companion formalisation to the article "Demodalising Goedel's God?
   Ultrafilters, Rigidity and Modal Collapse Revisited" (Logica Universalis;
   arXiv:2608.07578).

   This theory follows the embedding of Benzmueller & Paulson (2013) in the
   presentation of Benzmueller (KR 2020, Fig. 1). *)
(*>*)

theory HOML imports Main
begin

section \<open>Types\<close>

  typedecl i                                      \<comment> \<open>possible worlds\<close>
  typedecl e                                     \<comment> \<open>individuals / entities\<close>
  type_synonym \<sigma> = \<open>i \<Rightarrow> bool\<close>       \<comment> \<open>world-lifted propositions (truth sets)\<close>
  type_synonym \<gamma> = \<open>e \<Rightarrow> \<sigma>\<close>           \<comment> \<open>intensional properties of individuals\<close>
  type_synonym \<mu> = \<open>\<sigma> \<Rightarrow> \<sigma>\<close>
  type_synonym \<nu> = \<open>\<sigma> \<Rightarrow> \<sigma> \<Rightarrow> \<sigma>\<close>

  consts R :: \<open>i \<Rightarrow> i \<Rightarrow> bool\<close> (infixr \<open>r\<close> 70)   \<comment> \<open>accessibility relation\<close>

section \<open>Connectives\<close>

  abbreviation mfalse :: \<open>\<sigma>\<close> (\<open>\<^bold>\<bottom>\<close>) where \<open>\<^bold>\<bottom> \<equiv> \<lambda>w. False\<close>
  abbreviation mtrue :: \<open>\<sigma>\<close> (\<open>\<^bold>\<top>\<close>) where \<open>\<^bold>\<top> \<equiv> \<lambda>w. True\<close>
  abbreviation mnot :: \<open>\<mu>\<close> (\<open>\<^bold>\<not>_\<close> [52] 53) where \<open>\<^bold>\<not>\<phi> \<equiv> \<lambda>w. \<not>(\<phi> w)\<close>
  abbreviation mand :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<and>\<close> 51) where \<open>\<phi> \<^bold>\<and> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<and> (\<psi> w)\<close>
  abbreviation mor :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<or>\<close> 50) where \<open>\<phi> \<^bold>\<or> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<or> (\<psi> w)\<close>
  abbreviation mimp :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<rightarrow>\<close> 49) where \<open>\<phi> \<^bold>\<rightarrow> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<longrightarrow> (\<psi> w)\<close>
  abbreviation mequ :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<leftrightarrow>\<close> 48) where \<open>\<phi> \<^bold>\<leftrightarrow> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<longleftrightarrow> (\<psi> w)\<close>

text \<open>Negation of properties (Goedel's @{text \<open>\<sim>\<close>}; needed for axiom A1).\<close>

  abbreviation mnegpred :: \<open>\<gamma> \<Rightarrow> \<gamma>\<close> (\<open>\<rightharpoondown>_\<close> [52] 53) where \<open>\<rightharpoondown>\<Phi> \<equiv> \<lambda>x. \<^bold>\<not>(\<Phi> x)\<close>

text \<open>World-independent (rigid) equality.\<close>

  abbreviation meq :: \<open>'a \<Rightarrow> 'a \<Rightarrow> \<sigma>\<close> (infixr \<open>\<^bold>=\<close> 56) where \<open>x \<^bold>= y \<equiv> \<lambda>w. x = y\<close>
  abbreviation mneq :: \<open>'a \<Rightarrow> 'a \<Rightarrow> \<sigma>\<close> (infixr \<open>\<^bold>\<noteq>\<close> 56) where \<open>x \<^bold>\<noteq> y \<equiv> \<lambda>w. x \<noteq> y\<close>


section \<open>Modal operators\<close>

  abbreviation mbox :: \<open>\<mu>\<close> (\<open>\<^bold>\<box>_\<close> [52] 53) where \<open>\<^bold>\<box>\<phi> \<equiv> \<lambda>w. \<forall>v. (w r v) \<longrightarrow> (\<phi> v)\<close>
  abbreviation mdia :: \<open>\<mu>\<close> (\<open>\<^bold>\<diamond>_\<close> [52] 53) where \<open>\<^bold>\<diamond>\<phi> \<equiv> \<lambda>w. \<exists>v. (w r v) \<and> (\<phi> v)\<close>


section \<open>Quantifiers\<close>

text \<open>Possibilist (constant domain) quantifiers, polymorphic.\<close>

  abbreviation mall :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<forall>\<close>) where \<open>\<^bold>\<forall>\<Phi> \<equiv> \<lambda>w. \<forall>x. (\<Phi> x w)\<close>
  abbreviation mallB :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<forall>\<close> [8] 9) where \<open>\<^bold>\<forall>x. \<phi>(x) \<equiv> \<^bold>\<forall>\<phi>\<close>
  abbreviation mex :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<exists>\<close>) where \<open>\<^bold>\<exists>\<Phi> \<equiv> \<lambda>w. \<exists>x. (\<Phi> x w)\<close>
  abbreviation mexB :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<exists>\<close> [8] 9) where \<open>\<^bold>\<exists>x. \<phi>(x) \<equiv> \<^bold>\<exists>\<phi>\<close>

text \<open>Actualist (varying domain) quantifiers for individuals, guarded by an
explicit existence predicate.\<close>

  consts existsAt :: \<open>\<gamma>\<close> (infix \<open>@\<close> 69)

  abbreviation mallAct :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<forall>\<^sup>E\<close>) where \<open>\<^bold>\<forall>\<^sup>E\<Phi> \<equiv> \<lambda>w. \<forall>x. (x@w) \<longrightarrow> (\<Phi> x w)\<close>
  abbreviation mallActB :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<forall>\<^sup>E\<close> [8] 9) where \<open>\<^bold>\<forall>\<^sup>Ex. \<phi>(x) \<equiv> \<^bold>\<forall>\<^sup>E\<phi>\<close>
  abbreviation mexAct :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<exists>\<^sup>E\<close>) where \<open>\<^bold>\<exists>\<^sup>E\<Phi> \<equiv> \<lambda>w. \<exists>x. (x@w) \<and> (\<Phi> x w)\<close>
  abbreviation mexActB :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<exists>\<^sup>E\<close> [8] 9) where \<open>\<^bold>\<exists>\<^sup>Ex. \<phi>(x) \<equiv> \<^bold>\<exists>\<^sup>E\<phi>\<close>


section \<open>Validity\<close>

  abbreviation valid :: \<open>\<sigma> \<Rightarrow> bool\<close> (\<open>\<lfloor>_\<rfloor>\<close> [7] 8) where \<open>\<lfloor>\<psi>\<rfloor> \<equiv> \<forall>w. \<psi> w\<close>

section \<open>Sanity checks\<close>

text \<open>Only abbreviations have been introduced, so consistency is evident;
nitpick confirms it.\<close>

  lemma True nitpick [timeout = 120, satisfy, card e = 1, card i = 1, user_axioms, expect = genuine, show_all, format = 2, max_genuine = 4] oops

  lemma K: \<open>\<lfloor>(\<^bold>\<box>(\<phi> \<^bold>\<rightarrow> \<psi>)) \<^bold>\<rightarrow> (\<^bold>\<box>\<phi> \<^bold>\<rightarrow> \<^bold>\<box>\<psi>)\<rfloor>\<close> by simp
  lemma NEC: \<open>\<lfloor>\<phi>\<rfloor> \<Longrightarrow> \<lfloor>\<^bold>\<box>\<phi>\<rfloor>\<close> by simp

text \<open>Barcan formulas hold for possibilist but not for actualist quantifiers.\<close>

  lemma \<open>\<lfloor>(\<^bold>\<forall>x. \<^bold>\<box>(\<phi> x)) \<^bold>\<rightarrow> \<^bold>\<box>(\<^bold>\<forall>x. \<phi> x)\<rfloor>\<close> by simp
  lemma \<open>\<lfloor>\<^bold>\<box>(\<^bold>\<forall>x. \<phi> x) \<^bold>\<rightarrow> (\<^bold>\<forall>x. \<^bold>\<box>(\<phi> x))\<rfloor>\<close> by simp
  lemma \<open>\<lfloor>(\<^bold>\<forall>\<^sup>Ex. \<^bold>\<box>(\<phi> x)) \<^bold>\<rightarrow> \<^bold>\<box>(\<^bold>\<forall>\<^sup>Ex. \<phi> x)\<rfloor>\<close> nitpick [timeout = 120, card e = 1, card i = 2, expect = genuine] oops \<comment> \<open>countersatisfiable\<close>
  lemma \<open>\<lfloor>\<^bold>\<box>(\<^bold>\<forall>\<^sup>Ex. \<phi> x) \<^bold>\<rightarrow> (\<^bold>\<forall>\<^sup>Ex. \<^bold>\<box>(\<phi> x))\<rfloor>\<close> nitpick [timeout = 120, card e = 1, card i = 2, expect = genuine] oops \<comment> \<open>countersatisfiable\<close>

text \<open>The base logic is K: modal collapse is countersatisfiable.\<close>

  lemma \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<phi> \<^bold>\<rightarrow> \<^bold>\<box>\<phi>\<rfloor>\<close> nitpick [timeout = 120, card e = 1, card i = 2, user_axioms, show_all, expect = genuine] oops \<comment> \<open>countersatisfiable\<close>


text \<open>Symmetry of the accessibility relation (modal logic KB): postulated as
  axiom B in @{text ScottVariant}, @{text GoedelAx1Gen} and
  @{text AltEntailmentVariant}, and proved for the explicit models of
  @{text UFilterS5} and @{text Th4Underivability}.\<close>

  abbreviation \<open>symm \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x y. R x y \<longrightarrow> R y x)\<close>

text \<open>Reflexivity, transitivity and seriality, named in the same way; the first
  three together are the frame conditions of S5, stated as premises of the \<open>_S5\<close> lemmas
  (SimpleVariantHF, ExtensionalityTests), as axioms of Anderson's and
  Fitting's variants, and proved for the explicit model of UFilterS5.\<close>

  abbreviation \<open>reflexive \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x. R x x)\<close>
  abbreviation \<open>transitive \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x y z. R x y \<longrightarrow> R y z \<longrightarrow> R x z)\<close>
  abbreviation \<open>serial \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x. \<exists>y. R x y)\<close>

text \<open>Constant domains: every individual exists at every world. Stated as a
  premise of the countermodels of the \<open>_S5\<close> lemmas and of the Anderson and
  Fitting refutations, and proved for the model of UFilterS5.\<close>

  abbreviation \<open>constant_domains \<equiv> (\<forall>x w. x @ w)\<close>

text \<open>The collapse as an implication, @{text \<open>\<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>\<close>}, and as a biconditional,
  @{text \<open>\<Phi> \<^bold>\<leftrightarrow> \<^bold>\<box>\<Phi>\<close>}: the biconditional implies the implication in K, and under
  the reflexivity principle T the two coincide. So a countermodel to the
  implication is a fortiori one to the biconditional, and in any logic
  containing T nothing depends on the choice (footnote in Section 1 of the
  article).\<close>

  lemma MC_bicond_imp: \<open>\<lfloor>\<^bold>\<forall>\<Phi>. (\<Phi> \<^bold>\<leftrightarrow> \<^bold>\<box>\<Phi>) \<^bold>\<rightarrow> (\<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>)\<rfloor>\<close> by simp
  lemma MC_iff_T: assumes T: \<open>reflexive R\<close> shows \<open>\<lfloor>\<^bold>\<forall>\<Phi>. (\<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>) \<^bold>\<leftrightarrow> (\<Phi> \<^bold>\<leftrightarrow> \<^bold>\<box>\<Phi>)\<rfloor>\<close>
  proof -
    { fix w :: i and \<Phi> :: \<sigma>
      from T have ww: \<open>w r w\<close> by simp
      have \<open>(\<^bold>\<box>\<Phi>) w \<Longrightarrow> \<Phi> w\<close> using ww by auto
      hence \<open>((\<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>) \<^bold>\<leftrightarrow> (\<Phi> \<^bold>\<leftrightarrow> \<^bold>\<box>\<Phi>)) w\<close> by auto }
    thus ?thesis by auto
  qed

end
