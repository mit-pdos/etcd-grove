/- W54. Receipts for physical snapshot records, including the history
that a later torn read can observe after intervening crashes. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROpenR
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode Fs WalFs WalEnc go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (SDK)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- I-S and I-W. Every snapshot appended to this member's history has a
durability receipt, independently of the commit used by a later read. -/
def snapReceiptsR (sd : w64 → IProp GF) (H : WalHist) : IProp GF :=
  iprop(□ ∀ (m : SnapshotMetadataM) (al : Bool), ⌜WalOpG.snap m al ∈ H⌝ -∗ SDK sd (uint.nat m.Index'))

instance snapReceiptsR_persistent (sd : w64 → IProp GF) (H : WalHist) :
    Persistent (snapReceiptsR sd H) := by unfold snapReceiptsR; infer_instance

theorem snapReceiptsR_empty (sd : w64 → IProp GF) : ⊢ snapReceiptsR sd [] := by
  unfold snapReceiptsR
  iintro !> %m %al %h
  cases h

theorem snapReceiptsR_of_certs (cl : Cluster) (sd : w64 → IProp GF) (H : WalHist) :
    walHistCerts cl sd H ⊢ snapReceiptsR sd H := by
  unfold snapReceiptsR
  iintro #Hc !> %m %al %hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  iunfold walHistCerts at Hc
  ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert cl sd o) hi $$ Hc
  iunfold walOpCert at Hv
  icases Hv with ⟨-, #Hd⟩
  iunfold SDK; iright; iexists m.Index'; iframe Hd; ipureintro; rfl

theorem snapReceiptsR_snoc (cl : Cluster) (sd : w64 → IProp GF) (H : WalHist) (o : WalOp) :
    snapReceiptsR sd H ∗ walOpCert cl sd o ⊢ snapReceiptsR sd (H ++ [o]) := by
  unfold snapReceiptsR
  iintro ⟨#Hc,#Ho⟩ !> %m %al %hm
  rcases List.mem_append.mp hm with h | h
  · iapply Hc $$ %m %al %h
  have he := List.mem_singleton.mp h
  subst o
  iunfold walOpCert at Ho
  icases Ho with ⟨-, #Hd⟩
  iunfold SDK; iright; iexists m.Index'; iframe Hd; ipureintro; rfl

theorem snapReceiptsR_take (sd : w64 → IProp GF) (H : WalHist) (n : Nat) :
    snapReceiptsR sd H ⊢ snapReceiptsR sd (H.take n) := by
  unfold snapReceiptsR
  iintro #Hc !> %m %al %hm
  iapply Hc $$ %m %al %(List.mem_of_mem_take hm)

section
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- I-S and I-W. The WAL's recorded pre-crash history in the given
directory and generation carries receipts for all physical records. -/
def preReceiptsR (W : WalGS GF) (dir : GoString) (sd : w64 → IProp GF) : IProp GF :=
  iprop(∃ H, walPreH (W := W) dir H ∗ snapReceiptsR sd (walSrvHist H))

instance preReceiptsR_persistent (W : WalGS GF) (dir : GoString) (sd : w64 → IProp GF) :
    Persistent (preReceiptsR W dir sd) := by unfold preReceiptsR; infer_instance

theorem preReceiptsR_lookup (W : WalGS GF) (dir : GoString) (sd : w64 → IProp GF)
    (H : List (WalOpG WalEnt)) (p : w64 × w64)
    (hp : ∃ m al, WalOpG.snap m al ∈ H ∧ (m.Index',m.Term') = p) :
    preReceiptsR W dir sd ∗ walPreH (W := W) dir H ⊢ SDK sd (uint.nat p.1) := by
  unfold preReceiptsR snapReceiptsR
  iintro ⟨⟨%H0,#H0,#Hc⟩,#H⟩
  ihave %he := walPreH_agree (W := W) dir H H0 $$ H H0
  subst H0
  obtain ⟨m,al,hm,rfl⟩ := hp
  have h : WalOpG.snap m al ∈ walSrvHist H := by
    unfold walSrvHist
    exact List.mem_map.2 ⟨WalOpG.snap m al, List.mem_map_of_mem hm, rfl⟩
  iapply Hc $$ %m %al %h

/-- I-W and I-S. A named WAL may retain an older tail across crashes.
The new generation's element names either the current history, no
records, or that earlier tail. Return the view and disk share intact. -/
theorem preReceiptsR_crash (W W' : WalGS GF) (dir : GoString) (i : Nat) (d : WalDur)
    (sd : w64 → IProp GF) :
    ⊢ walCrashWal W W' -∗ walDiskAtI (W := W) dir i d -∗ WalFs.walNamed (W := W) dir i -∗
      preReceiptsR W dir sd -∗ snapReceiptsR sd (walSrvHist d.H) -∗
      walCrashWal W W' ∗ walDiskAtI (W := W) dir i d ∗ preReceiptsR W' dir sd := by
  iintro HC HD #HN #Hp #Hs
  icases walPreH_crash W W' dir i d $$ HC HD HN with ⟨HC,HD,%H0,#H0,Hor⟩
  iframe HC HD
  iunfold preReceiptsR
  iexists H0; iframe H0
  icases Hor with (%h | #Hprev)
  · rcases h with rfl | rfl
    · iexact Hs
    · simp only [walSrvHist, List.map_nil]; iapply snapReceiptsR_empty sd
  iunfold preReceiptsR at Hp
  icases Hp with ⟨%H,#H,#Hc⟩
  ihave %he := walPreH_agree (W := W) dir H0 H $$ Hprev H
  subst H; iexact Hc

end
/-- I-S. Reopen the prehistory at a new data floor from the same
record list used by dataOpenB. Its receipt map is indexed by Nat. -/
def recordIndicesR (H : WalHist) : List Nat :=
  H.filterMap fun o => match o with
    | .snap m _ => some (uint.nat m.Index')
    | _ => none

theorem recordIndicesR_lookup (H : WalHist) (j : Nat) :
    j ∈ recordIndicesR H ↔ ∃ m al, WalOpG.snap m al ∈ H ∧ uint.nat m.Index' = j := by
  rw [recordIndicesR,List.mem_filterMap]
  constructor
  · rintro ⟨o,ho,he⟩
    cases o with
    | snap m al => exact ⟨m, al, ho, Option.some.inj he⟩
    | _ => cases he
  · rintro ⟨m,al,h,rfl⟩
    exact ⟨_,h,rfl⟩

theorem snapReceiptsR_indices (sd : w64 → IProp GF) (H : WalHist) :
    snapReceiptsR sd H ⊣⊢ □ ∀ j, ⌜j ∈ recordIndicesR H⌝ → SDK sd j := by
  unfold snapReceiptsR
  constructor
  · iintro #H !> %j %hj
    obtain ⟨m,al,h,rfl⟩ := (recordIndicesR_lookup _ _).mp hj
    iapply H $$ %m %al %h
  · iintro #H !> %m %al %hm
    iapply H $$ %(uint.nat m.Index') %((recordIndicesR_lookup _ _).mpr ⟨m,al,hm,rfl⟩)

section
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- I-S. The prehistory row for the new generation and new floor.
The input data certificates have exactly dataOpenB's type. -/
theorem preReceiptsR_open (W : WalGS GF) (dir : GoString) (sd : w64 → IProp GF)
    (H : List (WalOpG WalEnt)) (A : List Nat) (hA : ∀ j ∈ recordIndicesR (walSrvHist H), j ∈ A) :
    walPreH (W := W) dir H ∗ (□ ∀ j, ⌜j ∈ A⌝ → SDK sd j) ⊢ preReceiptsR W dir sd := by
  iintro ⟨#Hp,#H⟩
  iunfold preReceiptsR
  iexists H; iframe Hp
  iapply (snapReceiptsR_indices sd _).2
  iintro !> %j %hj
  iapply H $$ %j %(hA _ hj)

end

/-- I-S and I-W. RecordSnapshotDrop changes no snapshot receipts. -/
theorem snapReceiptsR_restart (sd : w64 → IProp GF) (H : WalHist) :
    snapReceiptsR sd H ⊢ snapReceiptsR sd (walRestartHist H) := by
  unfold snapReceiptsR
  iintro #Hr !> %m %al %hm
  have h : WalOpG.snap m al ∈ H := by
    unfold walRestartHist at hm
    split at hm <;> simpa using hm
  iapply Hr $$ %m %al %h

/-- I-S and I-W. At the files themselves, recover the next generation's
receipt without consuming the crash witness or the files. This runs
before walFilesK_crashP takes the surviving prefix. -/
theorem walFilesK_receipts (a : WalA GF) (W' : WalGS GF) (id cid : w64) (i : Nat)
    (σ : StorContents) (Hs : WalHist) (dr : Bool) (sd : w64 → IProp GF) :
    letI := a.ext; letI := a.semOk; letI := a.has
    walCrashWal a.W W' ∗ walFilesK a id cid i σ Hs dr ∗ preReceiptsR a.W a.dir sd ∗ snapReceiptsR sd Hs ⊢
      walCrashWal a.W W' ∗ walFilesK a id cid i σ Hs dr ∗ preReceiptsR W' a.dir sd := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨HC,HK,#Hp,#Hr⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d,Hd,#Hn,#Hsy,%hf⟩
  ihave #Hs' : snapReceiptsR sd (walSrvHist d.H) $$ [Hr]
  · rw [hf.1.1]; split
    · iapply snapReceiptsR_restart sd Hs $$ Hr
    · iexact Hr
  icases preReceiptsR_crash a.W W' a.dir i d sd $$ HC Hd Hn Hp Hs' with ⟨HC,Hd,#Hp'⟩
  iframe HC Hp'
  iunfold walFilesK
  iexists d; iframe Hd Hn Hsy; ipureintro; exact hf

#print axioms preReceiptsR_crash
#print axioms walFilesK_receipts
/-- I-S and I-W. At the live handle, use its physical disk history before
walHistH_crashK takes the cut. The client keeps all linear resources. -/
theorem walHistH_receipts (h : WalH GF) (W' : WalGS GF) (Hs : WalHist) (sized : Bool)
    (sd : w64 → IProp GF) :
    letI := h.ext; letI := h.semOk; letI := h.has
    walCrashWal h.W W' ∗ walHistH h Hs sized ∗ preReceiptsR h.W h.dir sd ∗ snapReceiptsR sd Hs ⊢
      walCrashWal h.W W' ∗ walHistH h Hs sized ∗ preReceiptsR W' h.dir sd := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨HC,⟨%d,Hd,Ha,#Hn,%hf⟩,#Hp,#Hr⟩
  ihave #Hs' : snapReceiptsR sd (walSrvHist d.H) $$ [Hr]
  · rw [hf.2.2.2.1]; iexact Hr
  icases preReceiptsR_crash h.W W' h.dir h.γ.inc d sd $$ HC Hd Hn Hp Hs' with ⟨HC,Hd,#Hp'⟩
  iframe HC Hp'
  iexists d; iframe Hd Ha Hn; ipureintro; exact hf

#print axioms walHistH_receipts

section
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- I-S and I-W. Supply the data crash operation with the whole physical
receipt list. Retain the exact prehistory, so dataOpenB can return the
record certificates under its newly allocated floor via preReceiptsR_open.
The normal read set is still covered, and no record needs to be a base. -/
theorem storeCertR_pre (W : WalGS GF) (dir : GoString) (cl : Cluster)
    (sd : w64 → IProp GF) (w : Robust.WalAbs) (Hs : WalHist) :
    storeCertR cl sd w ∗ preReceiptsR W dir sd ∗ snapReceiptsR sd Hs ⊢
      ∃ (H : List (WalOpG WalEnt)) (C : List LogEntry) (A : List Nat),
        walPreH (W := W) dir H ∗ skelClb cl C ∗
        ⌜Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A ∧
          (∀ j ∈ recordIndicesR (walSrvHist H), j ∈ A) ∧
          (∀ j ∈ recordIndicesR Hs, j ∈ A)⌝ ∗ □ ∀ j, ⌜j ∈ A⌝ → SDK sd j := by
  unfold storeCertR preReceiptsR
  iintro ⟨⟨%C,%A,#HC,%hok,#Ha⟩,⟨%H,#Hp,#Hpre⟩,#Hnow⟩
  let B := recordIndicesR (walSrvHist H)
  let D := recordIndicesR Hs
  iexists H,C,(A ++ (B ++ D))
  iframe Hp HC
  isplitr
  · ipureintro
    refine ⟨⟨hok.1,?_⟩,fun j hj => List.mem_append_right _ (List.mem_append_left _ hj),
      fun j hj => List.mem_append_right _ (List.mem_append_right _ hj)⟩
    intro σ hσ
    obtain ⟨hw,hm⟩ := hok.2 σ hσ
    exact ⟨hw,fun j hj => List.mem_append_left _ (hm j hj)⟩
  iintro !> %j %hj
  rcases List.mem_append.mp hj with h | h
  · iapply Ha $$ %j %h
  rcases List.mem_append.mp h with hb | hd
  · ihave #Hb := (snapReceiptsR_indices sd (walSrvHist H)).1 $$ Hpre
    iapply Hb $$ %j %hb
  · ihave #Hd := (snapReceiptsR_indices sd Hs).1 $$ Hnow
    iapply Hd $$ %j %hd

/-- I-W and I-S. At walStart_boot0's walGhost_init, the prehistory map
and layout map are empty. Record the member's empty initial history
before returning the map authority to walStart. This initial receipt
holds at any data floor selected later. -/
theorem preReceiptsR_boot (W : WalGS GF) (dir : GoString) :
    ⊢ walPreAuth (W := W) ∅ ==∗ walPreRes (W := W) ∅ ∗
      □ ∀ sd : w64 → IProp GF, preReceiptsR W dir sd := by
  iintro Ha
  imod walPreAuth_get (W := W) ∅ dir [] $$ Ha with ⟨%P,%H,Ha,#Hp,%hP⟩
  have he : H = [] := by
    rcases hP.2 with h | h
    · simp at h
    · exact h.2
  subst H
  imodintro
  isplitl [Ha]
  · iunfold walPreRes
    iexists P; iframe Ha; ipureintro; intro d lay hl; simp at hl
  iintro !> %sd
  iunfold preReceiptsR
  iexists []; iframe Hp
  simp only [walSrvHist, List.map_nil]
  iapply snapReceiptsR_empty sd

#print axioms preReceiptsR_boot

end

#print axioms storeCertR_pre
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
