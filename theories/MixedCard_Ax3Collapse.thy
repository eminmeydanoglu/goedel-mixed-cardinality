(* Based on Christoph Benzmueller's arXiv:2608.07578v4 ancillary theories.
   New proofs using the upstream modal embedding and Scott definitions.
   Licensed under CC BY 4.0; see LICENSE. *)

theory MixedCard_Ax3Collapse imports HOML BaseDefs
begin

section \<open>Necessary existence and the frame\<close>

text \<open>The point property occurs in Benzmueller, Proofs Without Nominals, Theorem 7.
Here it is an essence in Scott's sense even for a nonactual individual.\<close>

lemma point_ess: \<open>((\<lambda>y u. y = a \<and> u = v) Ess a) v\<close> by auto

text \<open>Cf. Wernhard (2021), the elimination following Macro 23.\<close>

theorem NE_char: \<open>NE a v \<longleftrightarrow> (\<forall>u. \<not> v r u) \<or> ((\<forall>u. v r u \<longleftrightarrow> u = v) \<and> a @ v)\<close>
proof
  assume ne: \<open>NE a v\<close>
  from spec[OF ne, of \<open>\<lambda>y u. y = a \<and> u = v\<close>] point_ess[of a v]
  have \<open>\<forall>u. v r u \<longrightarrow> (\<exists>y. y @ u \<and> y = a \<and> u = v)\<close> by blast
  then show \<open>(\<forall>u. \<not> v r u) \<or> ((\<forall>u. v r u \<longleftrightarrow> u = v) \<and> a @ v)\<close> by blast
next
  assume \<open>(\<forall>u. \<not> v r u) \<or> ((\<forall>u. v r u \<longleftrightarrow> u = v) \<and> a @ v)\<close>
  then show \<open>NE a v\<close> by auto
qed

lemma G_unique:
  assumes Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
      and ga: \<open>G a w\<close> and gb: \<open>G b w\<close>
  shows \<open>a = b\<close>
proof -
  have decide: \<open>(\<not> P (\<lambda>x u. x = a) w) \<longleftrightarrow> P (\<lambda>x u. x \<noteq> a) w\<close>
    using spec[OF spec[OF Ax2a, of w], of \<open>\<lambda>x u. x = a\<close>] .
  then show ?thesis using spec[OF ga, of \<open>\<lambda>x u. x \<noteq> a\<close>]
    spec[OF gb, of \<open>\<lambda>x u. x = a\<close>] by auto
qed

context
  assumes Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
      and Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close>
begin

lemma T1gen: \<open>\<lfloor>\<^bold>\<forall>X. P X \<^bold>\<rightarrow> \<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EX)\<rfloor>\<close> using Ax2a Ax4 by blast
lemma P_universal: \<open>\<lfloor>P (\<lambda>x. \<^bold>\<top>)\<rfloor>\<close> using Ax2a Ax4 by blast

context
  assumes Ax3: \<open>\<lfloor>P NE\<rfloor>\<close>
begin

theorem serial_and_terminal:
  \<open>\<forall>w. \<exists>v. w r v \<and> (\<forall>u. v r u \<longleftrightarrow> u = v) \<and> (\<exists>a. a @ v)\<close>
proof -
  have witness: \<open>\<exists>v. w r v \<and> (\<exists>a. a @ v \<and> NE a v)\<close> for w
    using mp[OF spec[OF spec[OF T1gen, of w], of NE] spec[OF Ax3, of w]] .
  have ser: \<open>\<exists>u. v r u\<close> for v using witness[of v] by (elim exE conjE) auto
  show ?thesis
  proof
    fix w
    obtain v a where edge: \<open>w r v\<close> and act: \<open>a @ v\<close> and ne: \<open>NE a v\<close>
      using witness[of w] by (elim exE conjE) (rule that, assumption+)
    have \<open>\<forall>u. v r u \<longleftrightarrow> u = v\<close> using NE_char[of a v, THEN iffD1, OF ne] ser[of v] by blast
    with edge act show \<open>\<exists>v. w r v \<and> (\<forall>u. v r u \<longleftrightarrow> u = v) \<and> (\<exists>a. a @ v)\<close> by blast
  qed
qed

context
  assumes B: \<open>symm R\<close>
begin

theorem R_identity: \<open>\<forall>w v. w r v \<longleftrightarrow> w = v\<close>
  using serial_and_terminal B by metis

theorem actual_nonempty: \<open>\<forall>w. \<exists>a. a @ w\<close>
  using serial_and_terminal R_identity by metis

corollary MC_imp: \<open>\<lfloor>\<^bold>\<forall>\<Phi>. \<Phi> \<^bold>\<rightarrow> \<^bold>\<box>\<Phi>\<rfloor>\<close> using R_identity by simp
corollary MC_iff: \<open>\<lfloor>\<^bold>\<forall>\<Phi>. \<Phi> \<^bold>\<leftrightarrow> \<^bold>\<box>\<Phi>\<rfloor>\<close> using R_identity by simp

end
end
end

section \<open>Ultrafilters on the actual domain\<close>

definition proper_UF :: \<open>'a set \<Rightarrow> 'a set set \<Rightarrow> bool\<close> where
  \<open>proper_UF A U \<longleftrightarrow> U \<subseteq> Pow A \<and> A \<in> U \<and> {} \<notin> U \<and>
    (\<forall>S\<in>U. \<forall>T\<in>U. S \<inter> T \<in> U) \<and>
    (\<forall>S\<in>U. \<forall>T. S \<subseteq> T \<and> T \<subseteq> A \<longrightarrow> T \<in> U) \<and>
    (\<forall>S\<subseteq>A. (A - S \<in> U) \<longleftrightarrow> S \<notin> U)\<close>

lemma uf_carrier:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>S \<in> U \<Longrightarrow> S \<subseteq> A\<close>
  using uf[unfolded proper_UF_def, THEN conjunct1] by (meson Pow_iff subsetD)

lemma uf_top:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>A \<in> U\<close>
  using uf[unfolded proper_UF_def, THEN conjunct2, THEN conjunct1] .

lemma uf_bottom:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>{} \<notin> U\<close>
  using uf[unfolded proper_UF_def, THEN conjunct2, THEN conjunct2, THEN conjunct1] .

lemma uf_meet:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>S \<in> U \<Longrightarrow> T \<in> U \<Longrightarrow> S \<inter> T \<in> U\<close>
  using uf[unfolded proper_UF_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by (meson bspec)

lemma uf_up:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>S \<in> U \<Longrightarrow> S \<subseteq> T \<Longrightarrow> T \<subseteq> A \<Longrightarrow> T \<in> U\<close>
  using uf[unfolded proper_UF_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by (meson bspec)

lemma uf_complement:
  assumes uf: \<open>proper_UF A U\<close>
  shows \<open>S \<subseteq> A \<Longrightarrow> (A - S \<in> U) \<longleftrightarrow> S \<notin> U\<close>
  using uf[unfolded proper_UF_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast

lemma finite_member_singleton:
  assumes uf: \<open>proper_UF A U\<close> and fin: \<open>finite S\<close> and large: \<open>S \<in> U\<close>
  shows \<open>\<exists>a\<in>S. {a} \<in> U\<close>
  using fin large
proof (induction S rule: finite_induct)
  case empty
  then show ?case using uf_bottom[OF uf] by simp
next
  case (insert a S)
  have sub: \<open>insert a S \<subseteq> A\<close> using uf_carrier[OF uf insert.prems] .
  show ?case
  proof (cases \<open>{a} \<in> U\<close>)
    case False
    then have \<open>A - {a} \<in> U\<close> using uf_complement[OF uf, of \<open>{a}\<close>] sub by auto
    then have \<open>insert a S \<inter> (A - {a}) \<in> U\<close> using insert.prems uf unfolding proper_UF_def by blast
    moreover have \<open>insert a S \<inter> (A - {a}) = S\<close> using insert.hyps sub by blast
    ultimately show ?thesis using insert.IH by auto
  qed auto
qed

abbreviation actual where \<open>actual w \<equiv> {a. a @ w}\<close>
abbreviation ext_at where \<open>ext_at w X \<equiv> {a. a @ w \<and> X a w}\<close>
definition local_U where \<open>local_U w = {S. S \<subseteq> actual w \<and> P (\<lambda>x u. x \<in> S) w}\<close>

section \<open>Projecting positivity onto the worlds\<close>

lemma proper_UF_UNIV_I:
  assumes \<open>UNIV \<in> U\<close> \<open>{} \<notin> U\<close>
      and \<open>\<And>S T. S \<in> U \<Longrightarrow> T \<in> U \<Longrightarrow> S \<inter> T \<in> U\<close>
      and \<open>\<And>S T. S \<in> U \<Longrightarrow> S \<subseteq> T \<Longrightarrow> T \<in> U\<close>
      and \<open>\<And>S. UNIV - S \<in> U \<longleftrightarrow> S \<notin> U\<close>
  shows \<open>proper_UF UNIV U\<close>
  unfolding proper_UF_def using assms by auto

abbreviation pairs_U where \<open>pairs_U w \<equiv> {S. P (\<lambda>x u. (x,u) \<in> S) w}\<close>

context
  assumes Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close>
      and Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
      and Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close>
begin

lemma trace_ultrafilter:
  fixes f :: \<open>e \<Rightarrow> i \<Rightarrow> 'a\<close>
  shows \<open>proper_UF UNIV ({S. P (\<lambda>x u. f x u \<in> S) w})\<close>
proof -
  let ?U = \<open>{S. P (\<lambda>x u. f x u \<in> S) w}\<close>
  have top: \<open>UNIV \<in> ?U\<close> using P_universal[OF Ax2a Ax4] by simp
  have bot: \<open>{} \<notin> ?U\<close> using T1gen[OF Ax2a Ax4] by auto
  have meet: \<open>S \<in> ?U \<Longrightarrow> T \<in> ?U \<Longrightarrow> S \<inter> T \<in> ?U\<close> for S T
    using spec[OF spec[OF spec[OF Ax1, of w], of \<open>\<lambda>x u. f x u \<in> S\<close>], of \<open>\<lambda>x u. f x u \<in> T\<close>] by simp
  have up: \<open>S \<in> ?U \<Longrightarrow> S \<subseteq> T \<Longrightarrow> T \<in> ?U\<close> for S T
    using spec[OF spec[OF spec[OF Ax4, of w], of \<open>\<lambda>x u. f x u \<in> S\<close>], of \<open>\<lambda>x u. f x u \<in> T\<close>] by auto
  have comp: \<open>(UNIV - S \<in> ?U) \<longleftrightarrow> S \<notin> ?U\<close> for S
    using spec[OF spec[OF Ax2a, of w], of \<open>\<lambda>x u. f x u \<in> S\<close>] by simp
  show ?thesis by (rule proper_UF_UNIV_I[OF top bot meet up comp])
qed

lemma pairs_ultrafilter: \<open>proper_UF UNIV (pairs_U w)\<close>
  by (rule trace_ultrafilter[of \<open>\<lambda>x u. (x,u)\<close>])

context
  assumes Ax2b: \<open>\<lfloor>\<^bold>\<forall>\<phi>. P \<phi> \<^bold>\<rightarrow> \<^bold>\<box>(P \<phi>)\<rfloor>\<close>
begin

theorem projected_free_ultrafilter:
  assumes finite_fibres: \<open>\<And>v. w r v \<Longrightarrow> finite (actual v)\<close>
      and failure: \<open>\<not> (\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)) w\<close>
  defines \<open>V \<equiv> {T. P (\<lambda>x u. u \<in> T) w}\<close>
  shows \<open>proper_UF UNIV V \<and> (\<forall>v. {v} \<notin> V)\<close>
proof -
  let ?U = \<open>pairs_U w\<close>
  let ?C = \<open>{(a,v). w r v \<and> a @ v}\<close>
  have uf: \<open>proper_UF UNIV ?U\<close> by (rule pairs_ultrafilter)
  have lift: \<open>T \<in> V \<longleftrightarrow> UNIV \<times> T \<in> ?U\<close> for T by (simp add: V_def)
  have vuf: \<open>proper_UF UNIV V\<close>
    unfolding V_def by (rule trace_ultrafilter[of \<open>\<lambda>x u. u\<close>])
  have support: \<open>?C \<in> ?U\<close>
    using spec[OF spec[OF spec[OF Ax4, of w], of \<open>\<lambda>x u. True\<close>], of \<open>\<lambda>x u. (x,u) \<in> ?C\<close>]
      P_universal[OF Ax2a Ax4] by simp
  have free: \<open>{v} \<notin> V\<close> for v
  proof
    assume \<open>{v} \<in> V\<close>
    then have fibre: \<open>(UNIV \<times> {v}) \<inter> ?C \<in> ?U\<close> using lift uf_meet[OF uf _ support] by blast
    have edge: \<open>w r v\<close>
    proof (rule ccontr)
      assume \<open>\<not> w r v\<close>
      then have \<open>(UNIV \<times> {v}) \<inter> ?C = {}\<close> by auto
      with fibre uf_bottom[OF uf] show False by simp
    qed
    have eq: \<open>(UNIV \<times> {v}) \<inter> ?C = actual v \<times> {v}\<close> using edge by auto
    have fin: \<open>finite ((UNIV \<times> {v}) \<inter> ?C)\<close> using finite_fibres[OF edge] by (simp add: eq)
    obtain a where act: \<open>a @ v\<close> and single: \<open>{(a,v)} \<in> ?U\<close>
      using finite_member_singleton[OF uf fin fibre] by auto
    have \<open>G a v\<close>
    proof (intro allI impI)
      fix X :: \<open>\<gamma>\<close>
      assume pos: \<open>P X v\<close>
      have here: \<open>P X w\<close>
      proof (rule ccontr)
        assume \<open>\<not> P X w\<close>
        then have \<open>P (\<lambda>x u. \<not> X x u) w\<close> using spec[OF spec[OF Ax2a, of w], of X] by simp
        then have \<open>P (\<lambda>x u. \<not> X x u) v\<close> using spec[OF spec[OF Ax2b, of w], of \<open>\<lambda>x u. \<not> X x u\<close>] edge by blast
        with pos spec[OF spec[OF Ax2a, of v], of X] show False by blast
      qed
      have \<open>({(a,v)} \<inter> {(x,u). X x u}) \<in> ?U\<close>
        using uf_meet[OF uf single, of \<open>{(x,u). X x u}\<close>] here by simp
      moreover have \<open>{(a,v)} \<inter> {(x,u). X x u} = {}\<close> if \<open>\<not> X a v\<close> using that by auto
      ultimately show \<open>X a v\<close> using uf_bottom[OF uf] by metis
    qed
    with edge act failure show False by blast
  qed
  show ?thesis using vuf free by blast
qed

end
end

section \<open>The terminal world's actual domain\<close>

context
  fixes w :: i
  assumes terminal: \<open>\<forall>v. w r v \<longleftrightarrow> v = w\<close>
      and Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close>
begin

lemma local_mono: \<open>P X w \<Longrightarrow> ext_at w X \<subseteq> ext_at w Y \<Longrightarrow> P Y w\<close>
  using spec[OF spec[OF spec[OF Ax4, of w], of X], of Y] terminal by auto

lemma positivity_extension: \<open>P X w \<longleftrightarrow> ext_at w X \<in> local_U w\<close>
  unfolding local_U_def using local_mono[of X \<open>\<lambda>x u. x \<in> ext_at w X\<close>]
    local_mono[of \<open>\<lambda>x u. x \<in> ext_at w X\<close> X] by auto

context
  assumes Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
begin

lemma actual_G_singleton: \<open>a @ w \<and> G a w \<longleftrightarrow> {a} \<in> local_U w\<close>
proof
  assume h: \<open>a @ w \<and> G a w\<close>
  have \<open>P (\<lambda>x u. x \<in> {a}) w\<close>
    using h spec[OF spec[OF Ax2a, of w], of \<open>\<lambda>x u. x \<in> {a}\<close>] by blast
  with h show \<open>{a} \<in> local_U w\<close> unfolding local_U_def by auto
next
  assume h: \<open>{a} \<in> local_U w\<close>
  then have p: \<open>P (\<lambda>x u. x \<in> {a}) w\<close> and act: \<open>a @ w\<close> unfolding local_U_def by auto
  have \<open>X a w\<close> if \<open>P X w\<close> for X
  proof (rule ccontr)
    assume \<open>\<not> X a w\<close>
    hence \<open>ext_at w (\<lambda>x u. x \<in> {a}) \<subseteq> ext_at w (\<lambda>x u. \<not> X x u)\<close> by auto
    from local_mono[where X=\<open>\<lambda>x u. x \<in> {a}\<close> and Y=\<open>\<lambda>x u. \<not> X x u\<close>, OF p this] that spec[OF spec[OF Ax2a, of w], of X]
    show False by blast
  qed
  with act show \<open>a @ w \<and> G a w\<close> by blast
qed

context
  assumes Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close>
begin

theorem local_ultrafilter: \<open>proper_UF (actual w) (local_U w)\<close>
proof -
  let ?A = \<open>actual w\<close> and ?U = \<open>local_U w\<close>
  have top: \<open>?A \<in> ?U\<close> using positivity_extension[of \<open>\<lambda>x u. True\<close>]
    P_universal[OF Ax2a Ax4] by auto
  have bot: \<open>{} \<notin> ?U\<close> using positivity_extension[of \<open>\<lambda>x u. False\<close>]
    T1gen[OF Ax2a Ax4] by auto
  have meet: \<open>S \<inter> T \<in> ?U\<close> if \<open>S \<in> ?U\<close> \<open>T \<in> ?U\<close> for S T
  proof -
    have \<open>P (\<lambda>x u. x \<in> S \<and> x \<in> T) w\<close>
      using that spec[OF spec[OF spec[OF Ax1, of w], of \<open>\<lambda>x u. x \<in> S\<close>], of \<open>\<lambda>x u. x \<in> T\<close>]
      unfolding local_U_def by simp
    moreover have \<open>(\<lambda>x u::i. x \<in> S \<and> x \<in> T) = (\<lambda>x u. x \<in> S \<inter> T)\<close> by simp
    ultimately have \<open>P (\<lambda>x u. x \<in> S \<inter> T) w\<close> by metis
    with that show ?thesis unfolding local_U_def by auto
  qed
  have up: \<open>T \<in> ?U\<close> if \<open>S \<in> ?U\<close> \<open>S \<subseteq> T\<close> \<open>T \<subseteq> ?A\<close> for S T
    using local_mono[of \<open>\<lambda>x u. x \<in> S\<close> \<open>\<lambda>x u. x \<in> T\<close>] that unfolding local_U_def by auto
  have compl: \<open>(?A - S \<in> ?U) \<longleftrightarrow> S \<notin> ?U\<close> if \<open>S \<subseteq> ?A\<close> for S
  proof -
    have \<open>ext_at w (\<lambda>x u. x \<notin> S) = ?A - S\<close> by blast
    with positivity_extension[of \<open>\<lambda>x u. x \<notin> S\<close>]
      spec[OF spec[OF Ax2a, of w], of \<open>\<lambda>x u. x \<in> S\<close>] that
    show ?thesis unfolding local_U_def by simp
  qed
  show ?thesis unfolding proper_UF_def
    using top bot meet up compl unfolding local_U_def by (intro conjI) auto
qed

lemma terminal_unique_G:
  assumes fin: \<open>finite (actual w)\<close>
  shows \<open>\<exists>!a. a @ w \<and> G a w\<close>
proof -
  have \<open>actual w \<in> local_U w\<close> by (rule uf_top[OF local_ultrafilter])
  then obtain a where a: \<open>{a} \<in> local_U w\<close>
    using finite_member_singleton[OF local_ultrafilter fin] by blast
  have bearer: \<open>a @ w \<and> G a w\<close> using a actual_G_singleton by blast
  show ?thesis using bearer G_unique[OF Ax2a] by metis
qed

end
end
end

context
  assumes Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close>
      and Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
      and Ax3: \<open>\<lfloor>P NE\<rfloor>\<close>
      and Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close>
begin

theorem Th4_base_K:
  assumes fin: \<open>\<And>v. (\<forall>u. v r u \<longleftrightarrow> u = v) \<Longrightarrow> finite (actual v)\<close>
  shows \<open>\<lfloor>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close>
proof
  fix w
  obtain v where \<open>w r v\<close> and loop_only: \<open>\<forall>u. v r u \<longleftrightarrow> u = v\<close>
    using serial_and_terminal[OF Ax2a Ax4 Ax3] by blast
  with terminal_unique_G[OF loop_only Ax4 Ax2a Ax1 fin[OF loop_only]]
  show \<open>(\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)) w\<close> by blast
qed

corollary Th4_base_K_finite_e:
  assumes \<open>finite (UNIV :: e set)\<close>
  shows \<open>\<lfloor>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close>
  using assms by (intro Th4_base_K) (meson finite_subset subset_UNIV)

theorem Th4_finite_actual:
  assumes \<open>\<forall>w. finite {a. a @ w}\<close>
  shows \<open>\<lfloor>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close>
  using assms by (intro Th4_base_K) simp

corollary Th4_finite_e:
  assumes \<open>finite (UNIV :: e set)\<close>
  shows \<open>\<lfloor>\<^bold>\<diamond>(\<^bold>\<exists>\<^sup>EG)\<rfloor>\<close>
  using Th4_base_K_finite_e assms by blast

context
  assumes B: \<open>symm R\<close>
begin

theorem exists_unique_G_finite_actual:
  assumes \<open>finite {a. a @ w}\<close>
  shows \<open>\<exists>!a. a @ w \<and> G a w\<close>
  using R_identity[OF Ax2a Ax4 Ax3 B] assms
  by (intro terminal_unique_G[OF _ Ax4 Ax2a Ax1]) auto

theorem classification_forward:
  \<open>proper_UF (actual w) (local_U w) \<and>
   (\<forall>X. P X w \<longleftrightarrow> ext_at w X \<in> local_U w) \<and>
   (\<forall>a. a @ w \<and> G a w \<longleftrightarrow> {a} \<in> local_U w)\<close>
proof -
  have t: \<open>\<forall>u. w r u \<longleftrightarrow> u = w\<close> using R_identity[OF Ax2a Ax4 Ax3 B] by auto
  show ?thesis using local_ultrafilter[OF t Ax4 Ax2a Ax1]
    positivity_extension[OF t Ax4] actual_G_singleton[OF t Ax4 Ax2a] by blast
qed

end
end

section \<open>Reconstruction on arbitrary carriers\<close>

locale isolated_family =
  fixes A :: \<open>'i \<Rightarrow> 'e set\<close> and U :: \<open>'i \<Rightarrow> 'e set set\<close>
  assumes ultrafilters: \<open>\<And>w. proper_UF (A w) (U w)\<close>
begin

definition edge where \<open>edge (w::'i) v \<longleftrightarrow> w = v\<close>
definition pos where \<open>pos X w \<longleftrightarrow> {a\<in>A w. X a w} \<in> U w\<close>
definition implies_at where
  \<open>implies_at X Y w \<longleftrightarrow> (\<forall>v. edge w v \<longrightarrow> (\<forall>a\<in>A v. X a v \<longrightarrow> Y a v))\<close>
definition essence where
  \<open>essence X a w \<longleftrightarrow> X a w \<and> (\<forall>Y. Y a w \<longrightarrow> implies_at X Y w)\<close>
definition necessary where
  \<open>necessary a w \<longleftrightarrow> (\<forall>X. essence X a w \<longrightarrow> (\<forall>v. edge w v \<longrightarrow> (\<exists>b\<in>A v. X b v)))\<close>
definition godlike where
  \<open>godlike a w \<longleftrightarrow> (\<forall>X. pos X w \<longrightarrow> X a w)\<close>

lemma family_recovers:
  assumes \<open>S \<subseteq> A w\<close>
  shows \<open>pos (\<lambda>x u. x \<in> S) w \<longleftrightarrow> S \<in> U w\<close>
proof -
  have \<open>{a\<in>A w. a \<in> S} = S\<close> using assms by blast
  then show ?thesis by (simp add: pos_def)
qed

lemma family_nonempty: \<open>A w \<noteq> {}\<close>
  using uf_top[OF ultrafilters, of w] uf_bottom[OF ultrafilters, of w] by metis

theorem family_Ax1: \<open>pos X w \<and> pos Y w \<longrightarrow> pos (\<lambda>a v. X a v \<and> Y a v) w\<close>
proof -
  have \<open>{a\<in>A w. X a w \<and> Y a w} = {a\<in>A w. X a w} \<inter> {a\<in>A w. Y a w}\<close> by blast
  then show ?thesis unfolding pos_def using uf_meet[OF ultrafilters[of w], of \<open>{a\<in>A w. X a w}\<close> \<open>{a\<in>A w. Y a w}\<close>] by simp
qed

theorem family_Ax2a: \<open>\<not> pos X w \<longleftrightarrow> pos (\<lambda>a v. \<not> X a v) w\<close>
proof -
  have \<open>{a\<in>A w. \<not> X a w} = A w - {a\<in>A w. X a w}\<close> by blast
  then show ?thesis unfolding pos_def using uf_complement[OF ultrafilters[of w], of \<open>{a\<in>A w. X a w}\<close>] by auto
qed

theorem family_Ax2b: \<open>pos X w \<longrightarrow> (\<forall>v. edge w v \<longrightarrow> pos X v)\<close> by (simp add: edge_def)

lemma family_NE: \<open>necessary a w \<longleftrightarrow> a \<in> A w\<close>
proof
  assume ne: \<open>necessary a w\<close>
  have \<open>essence (\<lambda>b v. b = a \<and> v = w) a w\<close> unfolding essence_def implies_at_def by blast
  with ne show \<open>a \<in> A w\<close> unfolding necessary_def edge_def by blast
next
  assume \<open>a \<in> A w\<close>
  then show \<open>necessary a w\<close> unfolding necessary_def essence_def edge_def by blast
qed

theorem family_Ax3: \<open>pos necessary w\<close>
  using ultrafilters[of w] by (simp add: pos_def family_NE proper_UF_def)

theorem family_Ax4: \<open>pos X w \<and> implies_at X Y w \<longrightarrow> pos Y w\<close>
  unfolding pos_def implies_at_def edge_def by (intro impI, rule uf_up[OF ultrafilters]) auto

theorem family_B: \<open>edge w v \<longrightarrow> edge v w\<close> by (simp add: edge_def)

theorem family_G: \<open>godlike a w \<longleftrightarrow> {a} \<in> U w\<close>
proof
  assume g: \<open>godlike a w\<close>
  have top: \<open>pos (\<lambda>b v. b \<in> A v) w\<close> using ultrafilters[of w]
    by (simp add: pos_def proper_UF_def)
  from g top have act: \<open>a \<in> A w\<close> unfolding godlike_def by blast
  from g family_Ax2a[of \<open>\<lambda>b v. b = a\<close> w] have \<open>pos (\<lambda>b v. b = a) w\<close>
    unfolding godlike_def by blast
  moreover have \<open>{b\<in>A w. b = a} = {a}\<close> using act by blast
  ultimately show \<open>{a} \<in> U w\<close> unfolding pos_def by simp
next
  assume single: \<open>{a} \<in> U w\<close>
  have \<open>X a w\<close> if \<open>pos X w\<close> for X
  proof (rule ccontr)
    assume \<open>\<not> X a w\<close>
    then have \<open>{a} \<inter> {b\<in>A w. X b w} = {}\<close> by blast
    with uf_meet[OF ultrafilters single that[unfolded pos_def]] uf_bottom[OF ultrafilters, of w] show False by simp
  qed
  then show \<open>godlike a w\<close> unfolding godlike_def by blast
qed

end
context
  fixes U :: \<open>i \<Rightarrow> e set set\<close>
  assumes uf: \<open>\<And>w. proper_UF (actual w) (U w)\<close>
      and frame: \<open>\<And>w v. w r v \<longleftrightarrow> w = v\<close>
      and interpretation_P: \<open>\<And>X w. P X w \<longleftrightarrow> ext_at w X \<in> U w\<close>
begin

interpretation family: isolated_family actual U
  by unfold_locales (rule uf)

private lemma interpret_pos: \<open>P X w \<longleftrightarrow> family.pos X w\<close>
  unfolding family.pos_def using interpretation_P[of X w] by simp

theorem reconstruction_Ax1: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> P \<psi>) \<^bold>\<rightarrow> P (\<lambda>x. \<phi> x \<^bold>\<and> \<psi> x)\<rfloor>\<close>
  using family.family_Ax1 interpret_pos by blast
theorem reconstruction_Ax2a: \<open>\<lfloor>\<^bold>\<forall>\<phi>. \<^bold>\<not>(P \<phi>) \<^bold>\<leftrightarrow> P (\<rightharpoondown>\<phi>)\<rfloor>\<close>
  using family.family_Ax2a interpret_pos by blast
theorem reconstruction_Ax2b: \<open>\<lfloor>\<^bold>\<forall>\<phi>. P \<phi> \<^bold>\<rightarrow> \<^bold>\<box>(P \<phi>)\<rfloor>\<close>
  using frame by auto
theorem reconstruction_Ax3: \<open>\<lfloor>P NE\<rfloor>\<close>
proof -
  have ne: \<open>\<And>a w. NE a w \<longleftrightarrow> a @ w\<close> using NE_char frame by auto
  have \<open>ext_at w NE = actual w\<close> for w using ne by auto
  then show ?thesis using interpretation_P[of NE] uf_top[OF uf] by simp
qed
theorem reconstruction_Ax4: \<open>\<lfloor>\<^bold>\<forall>\<phi> \<psi>. (P \<phi> \<^bold>\<and> (\<phi> \<Rrightarrow> \<psi>)) \<^bold>\<rightarrow> P \<psi>\<rfloor>\<close>
proof -
  have eq: \<open>\<And>X Y w. family.implies_at X Y w \<longleftrightarrow> (X \<Rrightarrow> Y) w\<close>
    by (simp add: family.implies_at_def family.edge_def frame)
  show ?thesis
    by (intro allI impI, unfold interpret_pos, rule family.family_Ax4[THEN mp])
       (simp add: eq interpret_pos[symmetric])
qed
theorem reconstruction_B: \<open>symm R\<close> using frame by auto

end
end
