/- A frozen writer proves that the saved index covers the last write. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]


private theorem freezeWrites (γ : ApplyNames) (γr : ReadNames) (lw : GName)
    (k0 : Nat) (γil : GName) (qo : Option Qp) (s : ApplyState) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ∗
      freezeYOpt γ qo s ∗ batchWrites lw γ.ph.q γ.ph.m0.1 ={⊤}=∗
      freezeYOpt γ qo s ∗ savedWrites lw γ.ph.q γ.ph.m0.1 (ciEff γ s.k) := by
  let Pr := fun (e : w64) (_ : Data) => iprop(lastWriteHalf (GF := GF) γ.ph.q e ∗
    (⌜uint.Z e ≤ uint.Z γ.ph.m0.1⌝ ∨ ∃ nm : SrvLate, latePub lw nm))
  let Hc := fun (e : w64) (_ : Data) (m : w64) => (iprop(⌜uint.Z e ≤ uint.Z m⌝) : IProp GF)
  iintro ⟨#Hi,HY,Hbatch⟩
  iunfold batchWrites at Hbatch
  icases Hbatch with ⟨%e,Hf,Hguard⟩
  ihave #Hcert : lkCertW γ (crLink γr lw k0 γil) (Pr e) (Hc e) $$ []
  · iunfold lkCertW
    iintro !> %v ⟨Hlast,Hg⟩
    iunfold commitLkW
    iintro %st %m %_ %hok %hge HL
    ihave %hle : ⌜uint.Z e ≤ uint.Z m⌝ $$ [HL Hg Hlast]
    · iunfold consLk at HL
      isimp only [crLink,writerLink,writeLink,revisionLink] at HL
      icases HL with (⟨⟨HB,-⟩,-⟩ | ⟨-,⟨-,He⟩,-⟩)
      · icases Hg with (%h | ⟨%nm,#Hn⟩)
        · ipureintro; exact Int.le_trans h hge
        · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hn $HB]
      iunfold lastWriteHalf at Hlast He
      icombine Hlast He gives %hag
      ipureintro; rw [hag.2]; exact hok.1
    imodintro; iframe HL
    isplitl [Hlast Hg]; · unfold Pr; iframe Hlast Hg
    imodintro; ipureintro; exact hle
  imod freeze_certOpt γ qo s (crLink γr lw k0 γil) (Pr e) (Hc e) ∅
    $$ [HY Hf Hguard] with ⟨HY,⟨Hf,Hguard⟩,#Hle⟩
  · iframe Hi Hcert HY; unfold Pr; iframe Hf Hguard
  imodintro; iframe HY
  iunfold savedWrites
  iexists e; iframe Hf Hguard
  iexact Hle

/-- The witness is obtained while frozen, independently of whether the
hook advanced the index. The server can use the same rule for the final
stop commit and for a snapshot send. -/
theorem freezeHeld (fresh : Bool) (cl : Cluster) (tag : Option Nat) (γ : ApplyNames)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (γB : BNames) (P : BParams) :
    let TM := if fresh then freshClaimRow cl tag lw Ir Q else rtClaimRow cl tag lw Ir Q
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let Pk := batchLockInv γ (TM γ.ph γB P iprop(True) (fun _ => iprop(True)))
    let Pkh := batchLockInv γ (heldClaimRow T lw Ir Q γ γ.ph γB P iprop(True) (fun _ => iprop(True)))
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ⊢
      □ (∀ (qo : Option Qp) (s : ApplyState),
        freezeYOpt γ qo s ∗ Pk ={⊤}=∗ freezeYOpt γ qo s ∗ Pkh) := by
  intro TM T Pk Pkh
  iintro #Hi !> %qo %s ⟨HY,Hpk⟩
  isimp only [Pk,batchLockInv] at Hpk
  icases Hpk with ⟨%m,Hmt,HT,Hrest⟩
  rw [freezeYOpt_eq_Q]
  iunfold freezeYQ at HY
  icases HY with ⟨Hs,Hmq,Htok,Hcur⟩
  icombine Hmt Hmq gives %he
  ihave HY : freezeYOpt (GF := GF) γ qo s $$ [Hs Hmq Htok Hcur]
  · rw [freezeYOpt_eq_Q]; iunfold freezeYQ; iframe
  cases fresh <;> simp only [Pkh,heldClaimRow,T,batchLockInv,freshRtMeta,rtMeta,↓reduceIte,Bool.false_eq_true]
  all_goals
    isimp only [TM,rtClaimRow,freshClaimRow,rtMeta,freshRtMeta,↓reduceIte,Bool.false_eq_true] at HT
    icases HT with ⟨Hk,⟨HIr,Hbatch⟩,Hq⟩
    imod freezeWrites γ γr lw k0 γil qo s $$ [$Hi $HY $Hbatch] with ⟨HY,Hsaved⟩
    imodintro
    isplitl [HY]; · rw [← freezeYOpt_eq_Q]; iexact HY
    iexists m; iframe Hmt Hrest Hk HIr Hq
    iunfold heldAt
    ileft; rw [he.2]; iexact Hsaved

end Perennial.EtcdGrove.etcd_dist.Skel
