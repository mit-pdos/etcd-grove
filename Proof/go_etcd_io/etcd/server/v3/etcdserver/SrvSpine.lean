/- Lean-first (no Rocq counterpart).

# Making durable paths (CS-11, 2026-12-02)

The constructors of the server's durable paths (`osSpineDur`, `osPathDur`, `SrvKeep.lean`): a root
(`osPathDur_root`), a spine extended by a durable component (`osSpineDur_snoc`), and a path extended by a
directory `TouchDirAll` made (`osPathDur_child`). Moved, names, statements and proofs verbatim, from the member's
crash law (`examples/etcd/dist/crash/MemberCrash.lean`), so that the start's proofs (the spine `member/snap` of
`srvKeepRow`) can use them below the linking tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
public import GooseLang.Ext.Fs.TreeSharedCoh
public import GooseLang.Ext.Fs.TreeLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- A root is a durable path to its directory. -/
theorem osPathDur_root (L : GooseLocalGS GF) (R : Roots) (r : GoString) (j0 : Ino) (hr : (r, j0) ∈ R)
    (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R ={E}=∗ osPathDur (hG := ⟨G, L⟩) R r j0 := by
  iintro #Hsi
  imod osSharedInv_rootsOk (L := L) R hE $$ Hsi with %hR
  imodintro
  unfold osPathDur
  iexists r, j0, []
  rw [osSpineDur_nil (hG := ⟨G, L⟩)]
  isplitl [] <;> ipureintro
  · exact ⟨hR, hr, by simp, by simp [joinPath]⟩
  · rfl

/-- A durable spine extended by a durable component. -/
theorem osSpineDur_snoc (L : GooseLocalGS GF) (cs : List GoString) (j j' : Ino) (b : GoString)
    (h : NamesH) (J : Ino) (hJ : h.cur !! b = some (.dir J)) :
    ⊢ osSpineDur (hG := ⟨G, L⟩) j cs j' -∗ osNames (L := L) j' (.only [b]) DFrac.discard h -∗
      nameCrash (hG := ⟨G, L⟩) h j' b (· = some (.dir J)) -∗
      osSpineDur (hG := ⟨G, L⟩) j (cs ++ [b]) J := by
  induction cs generalizing j with
  | nil =>
    rw [osSpineDur_nil (hG := ⟨G, L⟩), List.nil_append, osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro %hj Hn Hc
    subst hj
    iexists h, J
    rw [osSpineDur_nil (hG := ⟨G, L⟩)]
    iframe Hn Hc
    isplit <;> ipureintro
    · exact hJ
    · rfl
  | cons c cs ih =>
    rw [osSpineDur_cons (hG := ⟨G, L⟩), List.cons_append, osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro ⟨%h1, %J1, Hn1, %hJ1, Hc1, Hs⟩ Hn Hc
    iexists h1, J1
    iframe Hn1 Hc1
    isplitl []
    · ipureintro; exact hJ1
    iapply ih J1 $$ Hs Hn Hc

/-- **A durable path extended by a directory `TouchDirAll` made** (its post: the claim on `b` naming `J`,
every entry writing `b` below `n`, `osCommitLb n`), the claim's fraction discarded. -/
theorem osPathDur_child (L : GooseLocalGS GF) (R : Roots) (d b : GoString) (j J : Ino) (h : NamesH)
    (n : Nat) (hb : NameOk b) (hJ : h.cur !! b = some (.dir J)) (hn : h.next ≤ n) (E : CoPset)
    (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osPathDur (hG := ⟨G, L⟩) R d j -∗
      osNames (L := L) j (.only [b]) DFrac.discard h -∗ osCommitLb (L := L) n ={E}=∗
      osPathDur (hG := ⟨G, L⟩) R (child d b) J := by
  iintro #Hsi #Hd Hn #Hlb
  imod osNames_histCoh (L := L) R j (.only [b]) DFrac.discard h hE $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hc : CrashLeaves h j b (· = some (.dir J)) n :=
    crashLeaves_mono (crashLeaves_of_coh hcoh (by simp [NameSet.Mem])
      (fun xe hxe => Nat.lt_of_lt_of_le (hcoh.1 xe hxe) hn))
      (fun v hv => by rw [hv, hJ])
  imodintro
  unfold osPathDur
  icases Hd with ⟨%r, %j0, %cs, %hp, Hs⟩
  obtain ⟨hR, hm, hcs, rfl⟩ := hp
  iexists r, j0, cs ++ [b]
  isplitl []
  · ipureintro
    refine ⟨hR, hm, ?_, (joinPath_snoc r cs b).symm⟩
    intro c hc'
    simp only [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · exact hcs c hc'
    · exact hb
  iapply osSpineDur_snoc L cs j0 j b h J hJ $$ Hs Hn
  unfold nameCrash
  iexists n
  iframe Hlb
  ipureintro; exact hc

/-- **A claim persisted** (its fraction discarded). -/
theorem osNames_persist (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) :
    osNames (L := L) j N dq h ⊢ |==> osNames (L := L) j N DFrac.discard h := by
  unfold osNames
  split
  · iintro H; imodintro; iexact H
  · unfold gElem; letI := (gooseOsGS (L := L)).osAllG
    exact wand_entails (ghostMapElem_persist _ _ _ _)

/-- **Two durable spines, one after the other.** -/
theorem osSpineDur_append (L : GooseLocalGS GF) (cs ds : List GoString) (j J1 J : Ino) :
    ⊢ osSpineDur (hG := ⟨G, L⟩) j cs J1 -∗ osSpineDur (hG := ⟨G, L⟩) J1 ds J -∗
      osSpineDur (hG := ⟨G, L⟩) j (cs ++ ds) J := by
  induction cs generalizing j with
  | nil =>
    rw [osSpineDur_nil (hG := ⟨G, L⟩), List.nil_append]
    iintro %hj Hs
    subst hj
    iexact Hs
  | cons c cs ih =>
    rw [osSpineDur_cons (hG := ⟨G, L⟩), List.cons_append, osSpineDur_cons (hG := ⟨G, L⟩)]
    iintro ⟨%h1, %J2, Hn1, %hJ1, Hc1, Hs⟩ Hd
    iexists h1, J2
    iframe Hn1 Hc1
    isplitl []
    · ipureintro; exact hJ1
    iapply ih J2 $$ Hs Hd

/-- **A durable one-name spine from a directory `TouchDirAll` made** (its post: a fraction of the claim on
`b` naming `J`, `h.next ≤ n`, `osCommitLb n`), the fraction discarded (CS-12). -/
theorem osSpineDur_one (L : GooseLocalGS GF) (R : Roots) (j : Ino) (b : GoString) (dq : DFrac)
    (h : NamesH) (J : Ino) (n : Nat) (hJ : h.cur !! b = some (.dir J)) (hn : h.next ≤ n) (E : CoPset)
    (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osNames (L := L) j (.only [b]) dq h -∗ osCommitLb (L := L) n ={E}=∗
      osSpineDur (hG := ⟨G, L⟩) j [b] J := by
  iintro #Hsi Hn #Hlb
  imod osNames_histCoh (L := L) R j (.only [b]) dq h hE $$ Hsi Hn with ⟨Hn, %hcoh⟩
  have hc : CrashLeaves h j b (· = some (.dir J)) n :=
    crashLeaves_mono (crashLeaves_of_coh hcoh (by simp [NameSet.Mem])
      (fun xe hxe => Nat.lt_of_lt_of_le (hcoh.1 xe hxe) hn))
      (fun v hv => by rw [hv, hJ])
  imod osNames_persist L j _ dq h $$ Hn with Hn
  imodintro
  rw [osSpineDur_cons (hG := ⟨G, L⟩)]
  iexists h, J
  iframe Hn
  isplitl []
  · ipureintro; exact hJ
  rw [osSpineDur_nil (hG := ⟨G, L⟩)]
  isplitl []
  · unfold nameCrash
    iexists n
    iframe Hlb
    ipureintro; exact hc
  ipureintro; rfl

/-- A whole claim, as two halves. -/
theorem osNames_halves (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) :
    osNames (L := L) j N (DFrac.own 1) h ⊢
      osNames (L := L) j N (DFrac.own (1 : Qp).half) h ∗ osNames (L := L) j N (DFrac.own (1 : Qp).half) h := by
  have e := (osNames_frac (L := L) j N (1 : Qp).half (1 : Qp).half h).1
  rwa [Qp.half_add_half] at e

end laws

/-! ### The instances a durable spine is stated at (CS-11) -/

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **A durable spine does not depend on which file-extension instances state it**: `HasExt.sem_eq` pins the
semantics to the program's, and the other instances are proofs (as `FsCtx.eq`). So the spine a WAL handle's
instances state (`h.ext`, `h.semOk`, `h.has`) is the one the program's instances state. -/
theorem osSpineDur_inst (S1 S2 : ExtSemantics fsExt) (ok1 : @FsSemOk S1) (ok2 : @FsSemOk S2)
    (h1 : @HasExt _ _ _ fsExt S1 fs_interp) (h2 : @HasExt _ _ _ fsExt S2 fs_interp)
    (j : Ino) (cs : List GoString) (J : Ino) :
    (letI := S1; letI := ok1; letI := h1; osSpineDur (GF := GF) j cs J) =
      (letI := S2; letI := ok2; letI := h2; osSpineDur (GF := GF) j cs J) := by
  obtain rfl : S1 = S2 := h1.sem_eq.symm.trans h2.sem_eq
  rfl

end inst
