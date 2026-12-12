/- Lean-first (no Rocq counterpart).

**The data side of a hook commit** (I-L, I-B, I-F). The configuration witness in a
database certificate supplies the committed log needed by the skeleton. The order
comes from the caller, e.g. the backend generation's floor.

The projection to the existing boxed certificate requires evidence at every future
stage. This can demand a strict image for data discarded before the boot window
closes. The direct step instead consumes a current observation together with the
payload. Its caller must supply an observation that pins the live backend generation
and establishes the database certificate and pre-Create row at that stage.

Defs tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B. The configuration witness alone supplies the committed log and the
image inequality. K1's concrete skeleton has trivial KV and configuration rows. -/
theorem dbCertP_commitStep (γ : SrvRaft) (o : Prop) (Dn S : Data)
    (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)) :
    dbCertP (GF := GF) γ o none S ⊢ dsICP γ o Dn S := by
  iintro #Hd
  ihave #Hcopy := Hd
  iunfold dbCertP at Hcopy
  icases Hcopy with ⟨-, ⟨%m, #Hconf, -⟩, -⟩
  icases confAt_committed γ.cl _ m $$ Hconf with ⟨%C, #Hlb, %hb⟩
  iunfold dsICP
  iexists C
  iunfold skelClb
  iframe Hlb Hd
  ipureintro
  exact ⟨⟨hb, trivial, fun _ => Or.inl rfl⟩, hle⟩

/-- I-F. This is a logical reduction. An unguarded stage reader for a saved
image is strictly stronger than an obligation just about the current pair. -/
theorem savedStage_to_kbStageIC (c : DataNU) (γb : GName) (Dn S : Data)
    (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)) :
    (□ ∀ n : Nat, monoNatAuthOwn (GF := GF) γb (1 : Qp).half n ==∗
      monoNatAuthOwn γb (1 : Qp).half n ∗ dbCertP c.γ (n < 3) none S ∗
      ⌜n < 2 → preCreateB S⌝) ⊢ □ kbStageIC c γb Dn S := by
  iintro #H
  iunfold kbStageIC
  iintro !> %n Ha
  imod H $$ %n Ha with ⟨Ha, #Hd, %hp⟩
  imodintro
  iframe Ha
  isplitr
  · iapply dbCertP_commitStep c.γ _ Dn S hle $$ Hd
  · ipureintro; exact hp

/-- I-F. Even if S has since been discarded, a saved kbStageIC is
replayable against the same stage counter once it reaches 3. -/
theorem kbStageIC_replay (c : DataNU) (γb : GName) (Dn S : Data) (n : Nat) (hn : 3 ≤ n) :
    □ kbStageIC (GF := GF) c γb Dn S -∗ monoNatAuthOwn γb (1 : Qp).half n ==∗
      monoNatAuthOwn γb (1 : Qp).half n ∗ srvImageOn c.γ (metaIdx S) S := by
  iintro #H Ha
  iunfold kbStageIC at H
  imod H $$ %n Ha with ⟨Ha, Hd, -⟩
  imodintro
  iframe Ha
  iunfold dsICP at Hd
  icases Hd with ⟨%C, -, -, Hdb⟩
  iunfold dbCertP at Hdb
  icases Hdb with ⟨(Himg | %hw), -, -⟩
  · iexact Himg
  · exact absurd hw.1 (Nat.not_lt.mpr hn)

open Classical in
/-- I-L, I-B, I-F. The caller chooses R, e.g. an observation witnessing the live
generation. Consume that observation together with the
payload's current share and put both back in the very same commit update. -/
theorem kbStageB_step_obs (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn S : Data)
    (E : CoPset) (R : IProp GF)
    (hle : uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)) :
    kbStageB c γf γb r Dl Dn -∗ R -∗
    (∀ n : Nat, monoNatAuthOwn γb (1 : Qp).half n -∗ R ={E}=∗
      monoNatAuthOwn γb (1 : Qp).half n ∗ R ∗ dbCertP c.γ (n < 3) none S ∗
      ⌜n < 2 → preCreateB S⌝) ={E}=∗
      kbStageB c γf γb r (if S = Dn then Dl else Dn) S ∗ R := by
  iintro HK HR H
  by_cases hS : S = Dn
  · subst hS
    rw [ite_eq_left rfl]
    imodintro
    iframe
  rw [ite_eq_right hS]
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  imod H $$ %n Ha HR with ⟨Ha, HR, Hd, %hpS⟩
  ihave Hic := dbCertP_commitStep c.γ _ Dn S hle $$ Hd
  imod kbStageB_step_at c γf γb r Dl Dn S n hpre hpS $$ Ha HK Hf Hic with HK
  imodintro
  iframe

end Perennial.EtcdGrove.etcd_dist.Skel
