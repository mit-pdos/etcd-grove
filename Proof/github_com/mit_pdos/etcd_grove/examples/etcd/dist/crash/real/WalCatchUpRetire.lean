/- I-CU, I-W. The old history name dies at Close. Its abstract companion
remains with the files and the next opening uses fresh history shares. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walAbsOfHist walNz walReadsOf WalAbs)
open Perennial.EtcdGrove.etcd_dist.Robust (keepTie keepTie_raise)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-CU, I-W. At Close's physical bound, retire the pinned owner's name with
both of its shares. Keep the actual named files, the abstract halves and the
tie for the full cut. Allocate two halves at the current history for reopen. -/
theorem ownerRetire (E : CoPset) (hE : ↑walHistKN ⊆ E) (h : WalH GF) (γs γw : GName)
    (cl : Cluster) (S : RaftState) (id cid : w64) (Hs0 H : WalHist) (m : Nat)
    (R : List StorContents) (hmd : h.md = walMetaEnc id cid)
    (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      walAbsU γw (1 : Qp).half (WalAbs.made h.md R R.length) -∗ keepTie cl S H m -∗
      WalFs.walSyncedLb h.dir h.γ.inc H.length ={E}=∗
        ⌜R = walReadsOf H ∧ walRestOkR Hs0 h.md H H.length (walAbsOfHist h.md H H.length)⌝ ∗
        (∃ σ, walFilesK h.toWalA id cid h.γ.inc σ H false) ∗ keepTie cl S H H.length ∗
        walAbsU γw (1 : Qp).half (WalAbs.made h.md R R.length) ∗
        walAbsU γw (1 : Qp).half (walAbsOfHist h.md H H.length) ∗
        ∃ γs', walHistShK γs' (1 : Qp).half H ∗ walHistShK γs' (1 : Qp).half H := by
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W
  iintro #Ho Hsh Hw #Ht #Hsy
  iunfold walHistInvK at Ho
  iinv Ho with Hi Hclose
  all_goals first | exact hE | skip
  icases Hi with (Hb | Htaken)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp GF)) $$ Htaken with ⟨%Hf, >Hfull⟩
    iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Hfull
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%H2, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%c, Hb⟩
  icases Hb with ⟨>Hr, >Hsh2, >Hab⟩
  ihave %Heq := walHistShK_agree γs _ _ H H2 $$ Hsh Hsh2
  subst Heq
  imod Hclose $$ [Hsh Hsh2] with -
  · inext; iright; iexists H
    iapply (walHistShK_split_half (GF := GF) γs H).2; iframe Hsh Hsh2
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hab, -⟩
  iunfold walAbsU at Hw
  icombine Hw Hab gives %Hag
  obtain ⟨-, hR, hc⟩ := WalAbs.made.inj Hag.2
  subst c
  subst R
  icases walHistH_disk h H true $$ Hr with ⟨%d, Hd, #Hnamed, %hf⟩
  obtain ⟨hmeta, hs, he, hr, hcut, hpur⟩ := hf
  have hi := hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)
  rw [List.take_length] at hi
  obtain ⟨σ, hread⟩ := Option.isSome_iff_exists.mp hi.1
  imod mono_list_own_alloc (GF := GF) H with ⟨%γs', Hfull, -⟩
  imodintro
  isplitr
  · ipureintro; exact ⟨rfl, walRestOkR_sync H.length hok hok.2.2.2.1 (Nat.le_refl _)⟩
  isplitl [Hd]
  · iexists σ
    iunfold walFilesK
    iexists d
    iframe Hd Hnamed Hsy
    ipureintro
    exact ⟨⟨hr, hread, hi.2.1, hi.2.2.1, hi.2.2.2.1, hmeta.trans hmd, hs, he rfl, hi.2.2.2.2⟩, hcut, hpur⟩
  isplitr
  · iapply keepTie_raise hok.2.2.2.1; iexact Ht
  iunfold walAbsU
  iframe Hw
  isplitl [Hab]
  · rw [walAbsOfHist, List.take_length, ← Robust.walReadsOf_length]
    iexact Hab
  iexists γs'
  iapply (closedHistory_split (GF := GF) γs' H).1; iexact Hfull

#print axioms ownerRetire
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
