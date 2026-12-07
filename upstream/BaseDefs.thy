(*<*)
(* BaseDefs.thy -- Definitions shared by all argument variants studied in the
   note; cf. Benzmueller (KR 2020, Fig. 3). *)
(*>*)

theory BaseDefs imports HOML
begin

section \<open>Positive properties\<close>

text \<open>@{term P} is the only primitive of Goedel's theory. Its type makes it
  range over \emph{intensions} of properties, i.e. over world-dependent concepts.\<close>

  consts P :: \<open>\<gamma> \<Rightarrow> \<sigma>\<close>

section \<open>Entailment\<close>

  abbreviation entails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<sqsubseteq>\<close> 60)    where \<open>X \<sqsubseteq> Y \<equiv> \<^bold>\<forall>\<^sup>Ez. X z \<^bold>\<rightarrow> Y z\<close>
  abbreviation nentails :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<Rrightarrow>\<close> 60)  where \<open>X \<Rrightarrow> Y \<equiv> \<^bold>\<box>(X \<sqsubseteq> Y)\<close>

text \<open>The alternative reading of necessary entailment discussed in Section 4.2
  of the article, which blocks the empty property from entailing everything; cf.
  Benzmueller and Scott (2025, Sect. 4.5) and Fuenmayor and Benzmueller (2017, fn. 13).\<close>

  abbreviation nentails' :: \<open>\<gamma> \<Rightarrow> \<gamma> \<Rightarrow> \<sigma>\<close> (infix \<open>\<Rrightarrow>\<^sup>c\<close> 60) where \<open>X \<Rrightarrow>\<^sup>c Y \<equiv> \<^bold>\<box>((X \<^bold>\<noteq> (\<lambda>x. \<^bold>\<bottom>)) \<^bold>\<and> (X \<sqsubseteq> Y))\<close>

section \<open>Collections of positive properties\<close>

  abbreviation Pos :: \<open>(\<gamma> \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> where \<open>Pos Z \<equiv> \<^bold>\<forall>X. Z X \<^bold>\<rightarrow> P X\<close>
  abbreviation conjOf :: \<open>\<gamma> \<Rightarrow> (\<gamma> \<Rightarrow> \<sigma>) \<Rightarrow> \<sigma>\<close> (infix \<open>\<Sqinter>\<close> 60) where \<open>X \<Sqinter> Z \<equiv> \<^bold>\<box>(\<^bold>\<forall>\<^sup>Eu. X u \<^bold>\<leftrightarrow> (\<^bold>\<forall>Y. Z Y \<^bold>\<rightarrow> Y u))\<close>

text \<open>@{term \<open>X \<Sqinter> Z\<close>}: modal property @{term X} is the (possibly infinite)
  conjunction of the modal properties in @{term Z}. This is the formal counterpart of
  Goedel's footnote to axiom A1, ``and for any number of summand[s]''; cf. Anderson
  and Gettings (1996) and Fitting (2002).\<close>

section \<open>Godlikeness, essence, necessary existence\<close>

  abbreviation G :: \<open>\<gamma>\<close> where \<open>G \<equiv> \<lambda>x. \<^bold>\<forall>Y. P Y \<^bold>\<rightarrow> Y x\<close>

text \<open>Essence in Scott's reading: the conjunct @{term \<open>Y x\<close>} is the addition
  that blocks the empty essence lemma and hence the inconsistency of Goedel's
  1970 manuscript detected by Leo-II.\<close>

  abbreviation Ess :: \<open>\<gamma> \<Rightarrow> e \<Rightarrow> \<sigma>\<close> (infix \<open>Ess\<close> 58) where \<open>Y Ess x \<equiv> Y x \<^bold>\<and> (\<^bold>\<forall>Z. Z x \<^bold>\<rightarrow> (Y \<Rrightarrow> Z))\<close>

text \<open>Goedel's own reading, without that conjunct; retained for the analysis in
  ExtensionalityTests.thy.\<close>

  abbreviation EssG :: \<open>\<gamma> \<Rightarrow> e \<Rightarrow> \<sigma>\<close> (infix \<open>EssG\<close> 58) where \<open>Y EssG x \<equiv> \<^bold>\<forall>Z. Z x \<^bold>\<rightarrow> (Y \<Rrightarrow> Z)\<close>
  abbreviation NE :: \<open>\<gamma>\<close> where \<open>NE \<equiv> \<lambda>x. \<^bold>\<forall>Y. (Y Ess x) \<^bold>\<rightarrow> \<^bold>\<box>(\<^bold>\<exists>\<^sup>EY)\<close>

section \<open>Collapse entails rigidity -- with no axiom at all\<close>

text \<open>Instantiating the modal collapse at @{text \<open>\<Phi> := P X\<close>} yields the
  rigidity of positivity. This direction of the equivalence of
  \<open>UFilterOnly.MC_iff_A4\<close> uses nothing but the definitions, which is why it is
  stated here, before any axiom is postulated.\<close>

  theorem A4_from_MC:
    assumes MC: \<open>\<lfloor>\<^bold>\<forall>\<Phi>. \<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>\<rfloor>\<close> shows \<open>\<lfloor>\<^bold>\<forall>X. P X \<^bold>\<rightarrow> \<^bold>\<box>(P X)\<rfloor>\<close>
  proof -
    { fix w :: i and X :: \<gamma>
      from spec[OF spec[OF MC, of w], of \<open>P X\<close>]
      have \<open>P X w \<longrightarrow> (\<forall>v. (w r v) \<longrightarrow> P X v)\<close> by simp }
    thus ?thesis by auto
  qed

end
