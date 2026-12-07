(* Based on Christoph Benzmueller's arXiv:2608.07578v4 ancillary theories.
   Two-world interpretation of the upstream connectives and definitions.
   Licensed under CC BY 4.0; see LICENSE. *)

theory MixedCard_BaseK imports Main
begin

text \<open>Both worlds see just W1. Positivity at either world evaluates the property there.\<close>
  datatype i = W0 | W1
  type_synonym e = unit
  type_synonym \<sigma> = \<open>i \<Rightarrow> bool\<close>
  type_synonym \<gamma> = \<open>e \<Rightarrow> \<sigma>\<close>
  type_synonym \<mu> = \<open>\<sigma> \<Rightarrow> \<sigma>\<close>
  type_synonym \<nu> = \<open>\<sigma> \<Rightarrow> \<sigma> \<Rightarrow> \<sigma>\<close>

section \<open>The frame: the model data interpreting the consts of HOML.thy\<close>

  definition R :: \<open>i \<Rightarrow> i \<Rightarrow> bool\<close> (infixr \<open>r\<close> 70)    where \<open>R \<equiv> \<lambda>w v. v = W1\<close>
  definition existsAt :: \<open>\<gamma>\<close> (infix \<open>@\<close> 69)           where \<open>existsAt \<equiv> \<lambda>x w. True\<close>
  abbreviation \<open>symm \<equiv> \<lambda>R:: i \<Rightarrow> i \<Rightarrow> bool. (\<forall>x y. R x y \<longrightarrow> R y x)\<close>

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

  definition P :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close> where \<open>P \<equiv> \<lambda>\<phi> w. \<phi> () W1\<close>
  abbreviation entails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<sqsubseteq>\<close> 60)    where \<open>X \<sqsubseteq> Y \<equiv> \<^bold>\<forall>\<^sup>Ez. X z \<^bold>\<rightarrow> Y z\<close>
  abbreviation nentails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<Rrightarrow>\<close> 60)  where \<open>X \<Rrightarrow> Y \<equiv> \<^bold>\<box>(X \<sqsubseteq> Y)\<close>
  abbreviation G :: \<open>\<gamma>\<close> where \<open>G \<equiv> \<lambda>x. \<^bold>\<forall>Y. P Y \<^bold>\<rightarrow> Y x\<close>
  abbreviation Ess :: \<open>\<gamma> \<Rightarrow> e \<Rightarrow> \<sigma>\<close> (infix \<open>Ess\<close> 58) where \<open>Y Ess x \<equiv> Y x \<^bold>\<and> (\<^bold>\<forall>Z. Z x \<^bold>\<rightarrow> (Y \<Rrightarrow> Z))\<close>
  abbreviation NE :: \<open>\<gamma>\<close> where \<open>NE \<equiv> \<lambda>x. \<^bold>\<forall>Y. (Y Ess x) \<^bold>\<rightarrow> \<^bold>\<box>(\<^bold>\<exists>\<^sup>EY)\<close>

theorem Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close> by (auto simp: P_def R_def existsAt_def)
theorem Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close> by (auto simp: P_def R_def existsAt_def)
theorem Ax2b: \<open>\<lfloor>\<^bold>\<forall>\<phi>. P \<phi> \<^bold>\<rightarrow> \<^bold>\<box>(P \<phi>)\<rfloor>\<close> by (auto simp: P_def R_def existsAt_def)
theorem Ax3: \<open>\<lfloor>P NE\<rfloor>\<close> by (auto simp: P_def R_def existsAt_def)
theorem Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close> by (auto simp: P_def R_def existsAt_def)

lemma B_fails: \<open>\<not> symm R\<close> unfolding R_def by (metis i.distinct(1))
lemma identity_fails: \<open>\<not> (\<forall>w v. w r v \<longleftrightarrow> w = v)\<close> unfolding R_def by (metis i.distinct(1))
theorem Th4: \<open>\<lfloor>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close> by (simp add: P_def R_def existsAt_def)

end
