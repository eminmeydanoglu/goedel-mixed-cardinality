(* Based on Christoph Benzmueller's arXiv:2608.07578v4 ancillary theories.
   World-trace adaptation of the upstream free-ultrafilter countermodel.
   Licensed under CC BY 4.0; see LICENSE. *)

theory MixedCard_Countermodel imports "HOL-Nonstandard_Analysis.Free_Ultrafilter"
begin

text \<open>The concrete embedding adapts Benzmueller's one-world model, interchanging the two carriers.\<close>
  type_synonym i = nat
  type_synonym e = unit
  type_synonym \<sigma> = \<open>i \<Rightarrow> bool\<close>
  type_synonym \<gamma> = \<open>e \<Rightarrow> \<sigma>\<close>
  type_synonym \<mu> = \<open>\<sigma> \<Rightarrow> \<sigma>\<close>
  type_synonym \<nu> = \<open>\<sigma> \<Rightarrow> \<sigma> \<Rightarrow> \<sigma>\<close>

section \<open>The frame: the model data interpreting the consts of HOML.thy\<close>

  definition R :: \<open>i \<Rightarrow> i \<Rightarrow> bool\<close> (infixr \<open>r\<close> 70)    where \<open>R \<equiv> \<lambda>w v. True\<close>
  definition existsAt :: \<open>\<gamma>\<close> (infix \<open>@\<close> 69)           where \<open>existsAt \<equiv> \<lambda>x w. True\<close>
  abbreviation \<open>symm \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x y. R x y \<longrightarrow> R y x)\<close>
  lemma R_symm: \<open>symm R\<close> by (simp add: R_def)

section \<open>Connectives, modal operators, quantifiers, validity (HOML.thy)\<close>

  abbreviation mfalse :: \<open>\<sigma>\<close> (\<open>\<^bold>\<bottom>\<close>) where \<open>\<^bold>\<bottom> \<equiv> \<lambda>w. False\<close>
  abbreviation mtrue :: \<open>\<sigma>\<close> (\<open>\<^bold>\<top>\<close>) where \<open>\<^bold>\<top> \<equiv> \<lambda>w. True\<close>
  abbreviation mnot :: \<open>\<mu>\<close> (\<open>\<^bold>\<not>_\<close> [52] 53) where \<open>\<^bold>\<not>\<phi> \<equiv> \<lambda>w. \<not>(\<phi> w)\<close>
  abbreviation mand :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<and>\<close> 51) where \<open>\<phi> \<^bold>\<and> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<and> (\<psi> w)\<close>
  abbreviation mor :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<or>\<close> 50) where \<open>\<phi> \<^bold>\<or> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<or> (\<psi> w)\<close>
  abbreviation mimp :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<rightarrow>\<close> 49) where \<open>\<phi> \<^bold>\<rightarrow> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<longrightarrow> (\<psi> w)\<close>
  abbreviation mequ :: \<open>\<nu>\<close> (infixr \<open>\<^bold>\<leftrightarrow>\<close> 48) where \<open>\<phi> \<^bold>\<leftrightarrow> \<psi> \<equiv> \<lambda>w. (\<phi> w) \<longleftrightarrow> (\<psi> w)\<close>
  abbreviation mnegpred :: \<open>\<gamma> \<Rightarrow> \<gamma>\<close> (\<open>\<rightharpoondown>_\<close> [52] 53) where \<open>\<rightharpoondown>\<Phi> \<equiv> \<lambda>x. \<^bold>\<not>(\<Phi> x)\<close>
  abbreviation meq :: \<open>'a \<Rightarrow> 'a \<Rightarrow> \<sigma>\<close> (infixr \<open>\<^bold>=\<close> 56) where \<open>x \<^bold>= y \<equiv> \<lambda>w. x = y\<close>
  abbreviation mneq :: \<open>'a \<Rightarrow> 'a \<Rightarrow> \<sigma>\<close> (infixr \<open>\<^bold>\<noteq>\<close> 56) where \<open>x \<^bold>\<noteq> y \<equiv> \<lambda>w. x \<noteq> y\<close>
  abbreviation mbox :: \<open>\<mu>\<close> (\<open>\<^bold>\<box>_\<close> [52] 53) where \<open>\<^bold>\<box>\<phi> \<equiv> \<lambda>w. \<forall>v. (w r v) \<longrightarrow> (\<phi> v)\<close>
  abbreviation mdia :: \<open>\<mu>\<close> (\<open>\<^bold>\<diamond>_\<close> [52] 53) where \<open>\<^bold>\<diamond>\<phi> \<equiv> \<lambda>w. \<exists>v. (w r v) \<and> (\<phi> v)\<close>
  abbreviation mall :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<forall>\<close>) where \<open>\<^bold>\<forall>\<Phi> \<equiv> \<lambda>w. \<forall>x. (\<Phi> x w)\<close>
  abbreviation mallB :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<forall>\<close> [8] 9) where \<open>\<^bold>\<forall>x. \<phi>(x) \<equiv> \<^bold>\<forall>\<phi>\<close>
  abbreviation mex :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<exists>\<close>) where \<open>\<^bold>\<exists>\<Phi> \<equiv> \<lambda>w. \<exists>x. (\<Phi> x w)\<close>
  abbreviation mexB :: \<open>('a \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<exists>\<close> [8] 9) where \<open>\<^bold>\<exists>x. \<phi>(x) \<equiv> \<^bold>\<exists>\<phi>\<close>
  abbreviation mallAct :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<forall>\<^sup>E\<close>) where \<open>\<^bold>\<forall>\<^sup>E\<Phi> \<equiv> \<lambda>w. \<forall>x. (x@w) \<longrightarrow> (\<Phi> x w)\<close>
  abbreviation mallActB :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<forall>\<^sup>E\<close> [8] 9) where \<open>\<^bold>\<forall>\<^sup>Ex. \<phi>(x) \<equiv> \<^bold>\<forall>\<^sup>E\<phi>\<close>
  abbreviation mexAct :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (\<open>\<^bold>\<exists>\<^sup>E\<close>) where \<open>\<^bold>\<exists>\<^sup>E\<Phi> \<equiv> \<lambda>w. \<exists>x. (x@w) \<and> (\<Phi> x w)\<close>
  abbreviation mexActB :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> (binder \<open>\<^bold>\<exists>\<^sup>E\<close> [8] 9) where \<open>\<^bold>\<exists>\<^sup>Ex. \<phi>(x) \<equiv> \<^bold>\<exists>\<^sup>E\<phi>\<close>
  abbreviation valid :: \<open>\<sigma> \<Rightarrow> bool\<close> (\<open>\<lfloor>_\<rfloor>\<close> [7] 8) where \<open>\<lfloor>\<psi>\<rfloor> \<equiv> \<forall>w. \<psi> w\<close>

  abbreviation \<open>reflexive \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x. R x x)\<close>
  abbreviation \<open>transitive \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x y z. R x y \<longrightarrow> R y z \<longrightarrow> R x z)\<close>
  abbreviation \<open>constant_domains \<equiv> (\<forall>x w. x @ w)\<close>
  lemma R_refl: \<open>reflexive R\<close> by (simp add: R_def)
  lemma R_trans: \<open>transitive R\<close> by (simp add: R_def)
  lemma const_dom: \<open>constant_domains\<close> by (simp add: existsAt_def)
section \<open>A free ultrafilter on the worlds\<close>
  definition U :: \<open>nat filter\<close> where \<open>U \<equiv> (SOME U. freeultrafilter U)\<close>
  lemma freeU: \<open>freeultrafilter U\<close> unfolding U_def by (rule someI_ex[OF freeultrafilter_Ex[OF infinite_UNIV_nat]])
  interpretation freeultrafilter U by (rule freeU)
  definition UF :: \<open>nat set set\<close> where \<open>UF \<equiv> {A. eventually (\<lambda>n. n \<in> A) U}\<close>
  lemma UF_top:  \<open>(\<And>n. \<phi> n) \<Longrightarrow> {n. \<phi> n} \<in> UF\<close> by (simp add: UF_def always_eventually)
  lemma UF_conj: \<open>\<lbrakk>{n. \<phi> n} \<in> UF; {n. \<psi> n} \<in> UF\<rbrakk> \<Longrightarrow> {n. \<phi> n \<and> \<psi> n} \<in> UF\<close>
    by (auto simp: UF_def intro: eventually_conj elim: eventually_mono)
  lemma UF_mono: \<open>\<lbrakk>{n. \<phi> n} \<in> UF; \<And>n. \<phi> n \<Longrightarrow> \<psi> n\<rbrakk> \<Longrightarrow> {n. \<psi> n} \<in> UF\<close>
    by (auto simp: UF_def elim: eventually_mono)
  lemma UF_not:  \<open>({n. \<not> \<phi> n} \<in> UF) \<longleftrightarrow> ({n. \<phi> n} \<notin> UF)\<close>
    by (simp add: UF_def eventually_not_iff)
  lemma UF_singleton: \<open>{n. n = a} \<notin> UF\<close>
    using singleton[of a] by (simp add: UF_def eq_commute)

  definition P :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> where \<open>P \<equiv> \<lambda>\<phi> w. {u. \<phi> () u} \<in> UF\<close>

  abbreviation entails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<sqsubseteq>\<close> 60)    where \<open>X \<sqsubseteq> Y \<equiv> \<^bold>\<forall>\<^sup>Ez. X z \<^bold>\<rightarrow> Y z\<close>
  abbreviation nentails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<Rrightarrow>\<close> 60)  where \<open>X \<Rrightarrow> Y \<equiv> \<^bold>\<box>(X \<sqsubseteq> Y)\<close>
  abbreviation G :: \<open>\<gamma>\<close> where \<open>G \<equiv> \<lambda>x. \<^bold>\<forall>Y. P Y \<^bold>\<rightarrow> Y x\<close>
  abbreviation Ess :: \<open>\<gamma> \<Rightarrow> e \<Rightarrow> \<sigma>\<close> (infix \<open>Ess\<close> 58) where \<open>Y Ess x \<equiv> Y x \<^bold>\<and> (\<^bold>\<forall>Z. Z x \<^bold>\<rightarrow> (Y \<Rrightarrow> Z))\<close>
  abbreviation NE :: \<open>\<gamma>\<close> where \<open>NE \<equiv> \<lambda>x. \<^bold>\<forall>Y. (Y Ess x) \<^bold>\<rightarrow> \<^bold>\<box>(\<^bold>\<exists>\<^sup>EY)\<close>

theorem Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close> by (auto simp: P_def intro: UF_conj)
theorem Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close> by (simp add: P_def UF_not)
theorem Ax2b: \<open>\<lfloor>\<^bold>\<forall>\<phi>. P \<phi> \<^bold>\<rightarrow> \<^bold>\<box>(P \<phi>)\<rfloor>\<close> by (simp add: P_def)
theorem Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close> unfolding P_def R_def existsAt_def by (intro allI impI, elim conjE, erule UF_mono) blast

lemma point_ess: \<open>((\<lambda>y u. y = a \<and> u = v) Ess a) v\<close> by auto

lemma NE_empty: \<open>\<not> NE a v\<close>
proof
  assume ne: \<open>NE a v\<close>
  from spec[OF ne, of \<open>\<lambda>y u. y = a \<and> u = v\<close>] point_ess[of a v]
  have \<open>v r Suc v \<longrightarrow> (\<exists>y. y @ Suc v \<and> y = a \<and> Suc v = v)\<close> by blast
  then show False by (simp add: R_def)
qed

theorem Ax3_fails: \<open>\<lfloor>\<^bold>\<not> P NE\<rfloor>\<close>
proof -
  have emp: \<open>{u. NE () u} = {}\<close> using NE_empty[of \<open>()\<close>] by blast
  have \<open>{} \<notin> UF\<close> using UF_not[of \<open>\<lambda>_. True\<close>] UF_top[of \<open>\<lambda>_. True\<close>] by simp
  then show ?thesis by (intro allI, unfold P_def, subst emp, assumption)
qed

lemma noG: \<open>\<lfloor>\<^bold>\<not> G x\<rfloor>\<close>
proof
  fix w
  have \<open>{u. u \<noteq> w} \<in> UF\<close> using UF_not UF_singleton by auto
  then have \<open>P (\<lambda>y u. u \<noteq> w) w\<close> by (simp add: P_def)
  then show \<open>\<not> G x w\<close> by blast
qed

theorem Th4_fails: \<open>\<lfloor>\<^bold>\<not>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close> using noG by auto

end
