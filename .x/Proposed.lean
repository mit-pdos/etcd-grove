/- Isolated check for #98, using the proposed definitions in 7856675098 on top of the uncarved tree. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataDefragTmp
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go.BasicIntoValInj] {GF : BundledGFunctors}
section
variable [hG : HeapGS .hasLC GF]
namespace snap
def snapDirOwnAtX (xs : List GoString) (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(∃ (sd : GoString) (R : Fs.Roots) (q qc : Qp) (n : Nat),
    ⌜p = snapDBPath sd⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.except xs) (DFrac.own 1) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ (b : GoString), (Fs.NameSet.except xs).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

def snapDirOwnAtC (p : w64 → GoString) (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  snapDirOwnAtX (snapDirNames ++ backend.defragTmpList) p J h

/-- The defragmentation cell's share of the snapshot directory's names; with `snapDirOwnAtC`, `snapDirOwnAt`'s whole claim. -/
def defragTmpOwn (sd : GoString) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (q qc : Qp) (J : Fs.Ino) (h : Fs.NamesH) (n : Nat),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd (DFrac.own q) J ∗
    Fs.osCallPerm (Fs.callKey R sd) qc ∗ Fs.osNames J (.only backend.defragTmpList) (DFrac.own 1) h ∗
    Fs.osCommitLb n ∗
    ⌜∀ b, b ∈ backend.defragTmpList → ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) →
       ∀ J' : Fs.Ino, h.valAfter J K b ≠ some (.dir J')⌝ ∗
    ⌜∀ b, b ∈ backend.defragTmpList → ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) →
       h.valAfter J K b ≠ none → b.length ≤ 255⌝)

end snap

def proposedInv (sd : GoString) (γd γk γl γh : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) : IProp GF :=
  iprop((∃ (J : Fs.Ino) (h : Fs.NamesH),
      (snap.snapDirOwnAt (snap.snapDBPath sd) J h ∗ ghostVar γh (1 : Qp).half (J, h)) ∨
      (snap.snapDirOwnAtC (GF := GF) (snap.snapDBPath sd) J h ∗ snapDirOpen γl)) ∗
    (snapDirBody sd γd img Rm ∨ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token γk))

end
end Perennial.EtcdGrove
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go.BasicIntoValInj] {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]

/-- The proposed two-arm producer has the exact input of the shared reader. -/
example (L : GooseLocalGS GF) (sd : GoString) (γd γk γl γh : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    inv snapDirN (proposedInv sd γd γk γl γh img Rm) ∗
      token γk ∗ (snapDirOpen γl -∗ snapCrash.tmpAccess L sd) ⊢ snapCrash.keepInput L sd γd img Rm := by
  exact snapCrash.keepInput_split L sd γd γk γl γh img Rm

variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]

omit [GoLocalContext] [go.Semantics] in
/-- The exact idle right plus the complement can be returned immediately
after splitting pinned names. -/
theorem carveIdle (L : GooseLocalGS GF) (sd : GoString) (J : Ino) (h : NamesH)
    (ne : FsNoErrAll) (E : CoPset) (hE : ↑osShN ⊆ E) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snap.snapDirOwnAt (snap.snapDBPath sd) J h ⊢
      |={E}=> snap.snapDirOwnAtC (GF := GF) (snap.snapDBPath sd) J (h.restrict J otherSnapNames) ∗
        snap.defragTmpOwn (GF := GF) sd := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  iintro Hd
  imod defragTmp_carve L sd J h ne E hE $$ Hd with ⟨%R, %q, %qc, #Hos, #Hsi, Hp, Hc, Hr, Ht⟩
  irevert Hp Hc
  rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
  iintro Hp Hc
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp, Hp'⟩
  icases (osCallPerm_split (callKey R sd) qc.half qc.half).1 $$ Hc with ⟨Hc, Hc'⟩
  iunfold snapPart at Hr Ht
  icases Hr with ⟨Hr, %n, #Hlb, %hs⟩
  icases Ht with ⟨Ht, %nt, #Hlbt, %hst⟩
  imodintro
  simp only [snap.snapDirOwnAtC, snap.snapDirOwnAtX, snap.defragTmpOwn, onFs_some hfs]
  isplitl [Hp Hc Hr]
  · iexists sd, R, q.half, qc.half, n
    iframe Hos Hsi Hp Hc Hlb
    isplitr; · ipureintro; rfl
    isplitl [Hr]; · iExactEq Hr; rfl
    ipureintro
    exact ⟨fun b hb ht K hk => (hs b hb K hk).1 ht, fun b hb K hk => (hs b hb K hk).2⟩
  iexists R, q.half, qc.half, J, h.restrict J (.only defragTmpList), nt
  iframe Hos Hsi Hp' Hc' Ht Hlbt
  ipureintro
  exact ⟨fun b hb K hk => (hst b hb K hk).1 (defragTmp_props hb).2.1, fun b hb K hk => (hst b hb K hk).2⟩



/-- A cell starting from the idle claim can register the read and keep
the create ticket. Both use the same invariant and directory. -/
theorem idleToCell (L : GooseLocalGS GF) (sd : GoString) (ne : FsNoErrAll) (E : CoPset) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snap.defragTmpOwn (GF := GF) sd ⊢ |={E}=>
      snapCrash.tmpAccess L sd ∗ ∃ (R : Roots) (q qc : Qp) (J : Ino) (γ : GName),
        osInv ∗ osSharedInv R ∗ osPathS R sd (.own q) J ∗ osCallPerm (callKey R sd) qc ∗
        inv defragTmpN (tmpRow L J γ) ∗ ghostVar γ (1 : Qp).half (none : Option (GoString × NamesH)) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold snap.defragTmpOwn
  rw [onFs_some hfs]
  iintro ⟨%R, %q, %qc, %J, %h, %n, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩
  irevert Hp
  rw [← Qp.half_add_half q]
  iintro Hp
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp, Hp'⟩
  imod defragTmp_alloc L J h defragTmpN E $$ [Hn] with ⟨%γ, #Hi, Hg⟩
  · iunfold snapPart; iframe Hn
    iexists n; iframe Hlb
    ipureintro
    exact fun b hb K hk => ⟨fun _ => hnd b hb K hk, hshort b hb K hk⟩
  imodintro
  isplitl [Hp']
  · iapply defragTmp_access L R sd J (.own q.half) γ defragTmpN ne defragTmpN_snap defragTmpN_shared
      $$ [$Hsi $Hp' $Hi]
  iexists R, q.half, qc, J, γ
  iframe Hos Hsi Hp Hc Hi Hg

end Perennial.EtcdGrove.etcd_dist.Skel
