/- Lean-first (no Rocq counterpart).

**The data directory lent to etcd's `main` in a way that a crash survives** (p2-su-start, 2026-12-25; I-F). `DataDirBridge.lean` turns the directory at
rest into `etcdmain.DataDir.own` and back, with nothing left behind: a crash while `main` has the directory would find no invariant that knows it.
Here the crash invariant keeps a share of everything it lends. The share it keeps is the data store's own probe window on the data directory
(`RestDBwP` at `P = some (false, …)`: half of the directory's claim, `DataURestW.lean`), whose crash law is already proved (`restDBwP_crash`), so no
new state of the directory is introduced.

* `restDBwP_lend`: the directory at rest gives `D.own`, at half the claim, and stays at rest at the window `x`.
* `restDBwP_unlend`: the way back, given `D.own` and `dirLeft` (the probe file that an earlier run may have left, which the window does not hold).
* `RestDBwFNL`: a member's rest form (`RestDBwFN`) at the window, with the same two and `restDBwFNL_crash`: a crash while the directory is lent leaves
  the member's rest form in the next generation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataDirBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

/-- **What `main` holds of the data directory at the window `x`** (the directory `x.2.2.2.1` at its claim `x.2.1`): half of the claim, in two equal
parts while there is no `member` (`x.2.2.2.2 = false`); else `member` claimed for good and half of the claim on the other names. -/
def lentDataDir [GooseExts] (x : ProbeW) (D : etcdmain.DataDir) : Prop :=
  x.1 = false ∧
  ((x.2.2.2.2 = false ∧ D = .there x.2.2.2.1 (.own 1) ⟨.except [], .own (1 : Qp).half.half, x.2.1⟩
      ⟨.except [], .own (1 : Qp).half.half, x.2.1⟩) ∨
    (x.2.2.2.2 = true ∧ ∃ hm : NamesH, D = .there x.2.2.2.1 (.own 1) ⟨.only [go!"member"], .discard, hm⟩
      ⟨.except [go!"member"], .own (1 : Qp).half, x.2.1⟩))

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The probe file an earlier run may have left in the lent directory, which the window leaves with `main`. -/
def dirLeft (L : GooseLocalGS GF) (x : ProbeW) : IProp GF := touchLeft (hG := ⟨G, atCtxD L⟩) x.2.1

private theorem path_self (L : GooseLocalGS GF) (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino)
    (hR : RootsOk R) (hr : (dir, j) ∈ R) : ⊢ osPathS (L := L) R dir dq j := by
  unfold osPathS
  iintro
  iexists dir, j, []
  isplitr
  · ipureintro
    exact ⟨hR, hr, (by intro c hc; simp at hc), (by simp [joinPath])⟩
  · simp only [osSpine]; itrivial

private theorem absent_of {j : Ino} {h : NamesH} {child b : GoString} (hs : lvlOwnP j h child true)
    (h1 : b ≠ go!".touch") (h2 : b ≠ child) : h.cur !! b = none := by
  cases hc : h.cur !! b with
  | none => rfl
  | some x =>
    have := hs.2 (fun _ => True) b (by rw [(hs.1 _).1 b h1, hc]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e
    · exact absurd e h1
    · exact absurd e h2

private theorem perm_half (L : GooseLocalGS GF) (k : GoString) (q : Qp) :
    osCallPerm (L := L) k q ⊢ osCallPerm (L := L) k q.half ∗ osCallPerm (L := L) k q.half := by
  have h := (osCallPerm_split (L := L) k q.half q.half).1
  rwa [Qp.half_add_half] at h

private theorem names_half (L : GooseLocalGS GF) (j : Ino) (N : NameSet) (h : NamesH) (q : Qp) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
    osNames (L := L) j N (.own q) h ⊣⊢ osNames (L := L) j N (.own q.half) h ∗ osNames (L := L) j N (.own q.half) h := by
  have h := osNames_frac (L := L) j N q.half q.half h
  rwa [Qp.half_add_half] at h

/-- **The directory at rest, lent** (see the file header). -/
theorem restDBwP_lend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    RestDBwP c img eqD o W Rm L d ⊢ ∃ (R : Roots) (qc : Qp) (x : ProbeW) (D : etcdmain.DataDir),
      ⌜(c.dd, x.2.2.2.1) ∈ R ∧ x.2.2.1 = qc ∧ lentDataDir x D ∧ D.hasProxy = false⌝ ∗
      osInv (L := atCtxD L) ∗ osSharedInv (L := atCtxD L) R ∗ D.own R c.dd qc ∗ dirLeft L x ∗
      RestDBwP c img eqD o W Rm L d (some x) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hp, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hd, Hm, Hs, Hr⟩, #Hpi⟩
  iunfold dataRootW at Hr
  icases Hr with ⟨#Hos, #Hab, #Hsi, %jd', Hpath, Hperm⟩
  ihave %hRok : ⌜RootsOk R⌝ $$ [Hpath]
  · iunfold osPathS at Hpath
    icases Hpath with ⟨%r, %j0, %cs, %hh, -⟩
    ipureintro; exact hh.1
  iunfold lvlRow at Hd
  icases Hd with ⟨%hl, Hn, Ht, Hlk⟩
  have hprox : hd.cur !! go!"proxy" = none := absent_of hl.1 (by decide) (by decide)
  simp only [lvlDq, lvlTouch, lvlH]
  icases (names_half (atCtxD L) jd _ hd 1).1 $$ Hn with ⟨Hn1, Hn2⟩
  rcases om with _ | m
  · -- no `member`
    have hos : os = none := hf.2.1 rfl
    subst hos
    simp only [lvlOff, Option.toList_none, List.map_nil, orow_none, rootPermW]
    icases perm_half (atCtxD L) (callKey R c.dd) 1 $$ Hperm with ⟨Hq1, Hq2⟩
    iexists R, (1 : Qp).half, (false, hd, (1 : Qp).half, jd, false),
      .there jd (.own 1) ⟨.except [], .own (1 : Qp).half.half, hd⟩ ⟨.except [], .own (1 : Qp).half.half, hd⟩
    isplitr
    · ipureintro
      exact ⟨hf.1, rfl, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, by simp [etcdmain.DataDir.hasProxy, hprox]⟩
    iframe Hos Hsi
    isplitl [Hn1 Hq1]
    · iapply (etcdmain.DataDir.own_whole R c.dd (1 : Qp).half (1 : Qp).half.half (1 : Qp).half.half jd (.own 1) (.except []) hd
        (by change _ ∉ _; simp) (by change _ ∉ _; simp)).1
      rw [Qp.half_add_half]
      iframe Hn1 Hq1
      iapply path_self _ R c.dd (.own 1) jd hRok hf.1
    isplitl [Ht]
    · iunfold dirLeft; iexact Ht
    iunfold RestDBwP
    iframe Hpi
    isplitr
    · ipureintro; exact hp
    iexists R, jd, hd, none, none, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, fun h => (by cases h), fun h => (by cases h)⟩
      rintro x hx; cases hx
      exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => (by cases h)⟩
    isplitl [Hn2 Hlk]
    · iunfold lvlRow
      isplitr
      · ipureintro; exact hl
      simp only [probeAt, lvlOff, Option.toList_none, List.map_nil, beq_self_eq_true, lvlDq, lvlTouch, lvlH]
      iframe Hn2 Hlk
    simp only [orow_none]
    iframe Hm Hs
    iunfold dataRootW
    iframe Hos Hab Hsi
    iexists jd'
    simp only [lvlDq, orow_none, rootPermW]
    iframe Hpath
    iright
    iexists (1 : Qp).half
    iframe Hq2
    ipureintro; exact Qp.half_add_half 1
  · -- `member` is there
    simp only [lvlOff, Option.toList_some, List.map_cons, List.map_nil, lvlLink, orow_some]
    icases Hlk with ⟨#Hsp, Hlk⟩
    ihave Hsp' := Hsp
    rw [osSpineDur_cons]
    icases Hsp' with ⟨%hm, %J, #Hmc, %hJ, -⟩
    -- a share of the call permission: of the root's, or of the snapshot directory's row
    ihave Hq : iprop(∃ qc : Qp, osCallPerm (L := atCtxD L) (callKey R c.dd) qc ∗
        (orow os (fun s => iprop(∃ (u : Option NamesH) (n : Nat), ⌜W s u ∧ settledLb s.1 s.2 n⌝ ∗
            commitLbOr L n ∗ osSpineDur jd [go!"member", go!"snap"] s.1 ∗
            Robust.dataSnapCall L (c.toN R) ∗
            rmWinRow L s.1 s.2 u ∗ dbRowP c o L s.2 d ∗
            snapCrash.rawRow none R (config.snapDirOf c.dd) c.γsd (img L) Rm M E))
          iprop(⌜M = ∅ ∧ E = ∅ ∧ ∀ s, W s none⌝ ∗ ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) ∗
            orow (linkNew none) (fun x => iprop(⌜x.2.cur !! go!"db" = none⌝ ∗
                osNames (L := atCtxD L) x.1 (.except []) (DFrac.own (1 : Qp).half) x.2))
              iprop(emp)) ∗
          orow os (fun s => osSpineDur jd' [go!"member", go!"snap"] s.1) (rootPermW L R c.dd (some qc)))) $$ [Hs Hperm]
    · rcases os with _ | s
      · simp only [orow_none, rootPermW]
        icases perm_half (atCtxD L) (callKey R c.dd) 1 $$ Hperm with ⟨Hq1, Hq2⟩
        iexists (1 : Qp).half
        iframe Hq1 Hs
        iright
        iexists (1 : Qp).half
        iframe Hq2
        ipureintro; exact Qp.half_add_half 1
      · simp only [orow_some]
        icases Hs with ⟨%u, %n, %hu, Hc, Hsn, Hcall, Hrest⟩
        iunfold Robust.dataSnapCall at Hcall
        icases Hcall with ⟨%hcl, Hcos, %qc, Hq⟩
        have hk : callKey (c.toN R).R (config.snapDirOf (c.toN R).dd) = callKey R c.dd := by
          rw [hcl.2.2]; exact callKey_joinPath hRok hf.1 _
        rw [hk]
        icases perm_half (atCtxD L) (callKey R c.dd) qc $$ Hq with ⟨Hq1, Hq2⟩
        iexists qc.half
        iframe Hq1 Hperm
        iexists u, n
        iframe Hc Hsn Hrest
        isplitr
        · ipureintro; exact hu
        iunfold Robust.dataSnapCall
        isplitr
        · ipureintro; exact hcl
        iframe Hcos
        iexists qc.half
        rw [hk]; iexact Hq2
    icases Hq with ⟨%qc, Hq, Hs, Hperm⟩
    iexists R, qc, (false, hd, qc, jd, true),
      .there jd (.own 1) ⟨.only [go!"member"], .discard, hm⟩ ⟨.except [go!"member"], .own (1 : Qp).half, hd⟩
    isplitr
    · ipureintro
      exact ⟨hf.1, rfl, ⟨rfl, .inr ⟨rfl, hm, rfl⟩⟩, by simp [etcdmain.DataDir.hasProxy, hprox]⟩
    iframe Hos Hsi
    isplitl [Hn1 Hq]
    · iapply (etcdmain.DataDir.own_restart R c.dd qc jd (.own 1) .discard (.own (1 : Qp).half) hm hd).1
      iframe Hn1 Hq Hmc
      iapply path_self _ R c.dd (.own 1) jd hRok hf.1
    isplitl [Ht]
    · iunfold dirLeft; iexact Ht
    iunfold RestDBwP
    iframe Hpi
    isplitr
    · ipureintro; exact hp
    iexists R, jd, hd, some m, os, M, E
    isplitr
    · ipureintro
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, fun h => (by cases h), fun h => (by cases h)⟩
      rintro x hx; cases hx
      exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => (by cases h)⟩
    isplitl [Hn2 Hlk]
    · iunfold lvlRow
      isplitr
      · ipureintro; exact hl
      simp only [probeAt, lvlOff, Option.toList_some, List.map_cons, List.map_nil, beq_self_eq_true, lvlDq, lvlTouch, lvlH,
        lvlLink, orow_some]
      rw [osSpineDur_cons]
      iframe Hn2 Hlk Hsp
    simp only [orow_some]
    isplitl [Hm]
    · iExactEq Hm; rfl
    iframe Hs
    iunfold dataRootW
    iframe Hos Hab Hsi
    iexists jd'
    simp only [lvlDq, winQ, probeQ]
    iframe Hpath Hperm

/-- **The way back** (see the file header). The roots that `main` names are the machine's (`osSharedInv`). -/
theorem restDBwP_unlend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF)
    (L : GooseLocalGS GF) (d : DA) (R : Roots) (x : ProbeW) (D : etcdmain.DataDir) (hx : lentDataDir x D) (Em : CoPset)
    (hEm : (↑Fs.osShN : CoPset) ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    osSharedInv (L := atCtxD L) R ∗ D.own R c.dd x.2.2.1 ∗ dirLeft L x ∗ RestDBwP c img eqD o W Rm L d (some x) ⊢
      |={Em}=> RestDBwP c img eqD o W Rm L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨lv, hd, q, jd, b⟩ := x
  obtain ⟨hlv, hD⟩ := hx
  simp only at hlv hD
  subst hlv
  iintro ⟨#HsiR, HD, Ht, H⟩
  iunfold RestDBwP at H
  icases H with ⟨%hp, ⟨%R0, %jd0, %hd0, %om, %os, %M, %E, %hf, Hd, Hm, Hs, Hr⟩, #Hpi⟩
  iunfold dataRootW at Hr
  icases Hr with ⟨#Hos, #Hab, #Hsi, %jd', Hpath, Hperm⟩
  imod osSharedInv_roots (L := atCtxD L) R0 Em hEm $$ Hsi with Hr0
  imod osSharedInv_roots (L := atCtxD L) R Em hEm $$ HsiR with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  obtain ⟨hrd, hmo, hne, hsn, hpa⟩ := hf
  obtain ⟨rfl, rfl, hb⟩ := (hpa.1 _ rfl).1 rfl
  simp only at hb
  subst hb
  iunfold lvlRow at Hd
  simp only [probeAt, beq_self_eq_true, lvlDq, lvlTouch, lvlH]
  icases Hd with ⟨%hl, Hn, -, Hlk⟩
  iunfold dirLeft at Ht
  -- the claim whole again, and the call permission
  ihave Hback : iprop(osCallPerm (L := atCtxD L) (callKey R0 c.dd) q ∗
      osNames (L := atCtxD L) jd0 (.except (lvlOff go!"member" om false)) (.own 1) hd0) $$ [HD Hn]
  · rcases hD with ⟨hb, rfl⟩ | ⟨hb, hm, rfl⟩
    · rcases om with _ | m
      rotate_left
      · cases hb
      icases (etcdmain.DataDir.own_whole R0 c.dd q (1 : Qp).half.half (1 : Qp).half.half jd0 (.own 1) (.except []) hd0
        (by change _ ∉ _; simp) (by change _ ∉ _; simp)).2 $$ HD with ⟨-, Hq, Hn1⟩
      rw [Qp.half_add_half]
      iframe Hq
      iapply (names_half (atCtxD L) jd0 _ hd0 1).2
      isplitl [Hn1]
      · iExactEq Hn1; rfl
      iExactEq Hn; rfl
    · rcases om with _ | m
      · cases hb
      icases (etcdmain.DataDir.own_restart R0 c.dd q jd0 (.own 1) .discard (.own (1 : Qp).half) hm hd0).2 $$ HD with ⟨-, Hq, -, Hn1⟩
      iframe Hq
      iapply (names_half (atCtxD L) jd0 _ hd0 1).2
      isplitl [Hn1]
      · iExactEq Hn1; rfl
      iExactEq Hn; rfl
  icases Hback with ⟨Hq, Hn⟩
  imodintro
  iunfold RestDBwP
  iframe Hpi
  isplitr
  · ipureintro; exact hp
  iexists R0, jd0, hd0, om, os, M, E
  isplitr
  · ipureintro; exact ⟨hrd, hmo, hne, hsn, probeAgree_none _ _ _ _⟩
  isplitl [Hn Ht Hlk]
  · iunfold lvlRow
    isplitr
    · ipureintro; exact hl
    simp only [lvlDq, lvlTouch, lvlH]
    iframe Hn Ht Hlk
  isplitl [Hm]
  · iExactEq Hm; rfl
  iframe Hs
  iunfold dataRootW
  iframe Hos Hab Hsi
  iexists jd'
  simp only [lvlDq, winQ, probeQ]
  iframe Hpath
  rcases os with _ | s
  · simp only [orow_none, rootPermW]
    icases Hperm with (%h1 | ⟨%qs, %h1, Hq2⟩)
    · subst h1; iexact Hq
    · rw [← h1]
      iapply (osCallPerm_split (L := atCtxD L) (callKey R0 c.dd) qs q).2
      iframe Hq2 Hq
  · simp only [orow_some]
    iexact Hperm

/-- **A member's rest form with its data directory lent** at the window `x` (`RestDBwFN` is it without a window). -/
def RestDBwFNL (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (d : DA) (x : ProbeW) : IProp GF :=
  iprop(RestDBwP c img eqD (noRecord w) noWin (rmLawWN NR w d) L d (some x) ∗
    floorRestWN (hG := ⟨G, atCtxD L⟩) c NR w d)

theorem restDBwFN_lend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (d : DA) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    RestDBwFN c img eqD NR w L d ⊢ ∃ (R : Roots) (qc : Qp) (x : ProbeW) (D : etcdmain.DataDir),
      ⌜(c.dd, x.2.2.2.1) ∈ R ∧ x.2.2.1 = qc ∧ lentDataDir x D ∧ D.hasProxy = false⌝ ∗
      osInv (L := atCtxD L) ∗ osSharedInv (L := atCtxD L) R ∗ D.own R c.dd qc ∗ dirLeft L x ∗
      RestDBwFNL c img eqD NR w L d x := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBwFN at H
  icases H with ⟨H, Hfl⟩
  iunfold RestDBwN at H
  icases restDBwP_lend c img eqD (noRecord w) noWin (rmLawWN NR w d) L d $$ H with ⟨%R, %qc, %x, %D, %hD, Hos, Hsi, HD, Ht, H⟩
  iexists R, qc, x, D
  iframe Hos Hsi HD Ht
  isplitr
  · ipureintro; exact hD
  iunfold RestDBwFNL
  iframe H Hfl

theorem restDBwFNL_unlend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (d : DA) (R : Roots) (x : ProbeW)
    (D : etcdmain.DataDir) (hx : lentDataDir x D) (Em : CoPset) (hEm : (↑Fs.osShN : CoPset) ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    osSharedInv (L := atCtxD L) R ∗ D.own R c.dd x.2.2.1 ∗ dirLeft L x ∗ RestDBwFNL c img eqD NR w L d x ⊢
      |={Em}=> RestDBwFN c img eqD NR w L d := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Hsi, HD, Ht, H⟩
  iunfold RestDBwFNL at H
  icases H with ⟨H, Hfl⟩
  imod restDBwP_unlend c img eqD (noRecord w) noWin (rmLawWN NR w d) L d R x D hx Em hEm $$ [Hsi HD Ht H] with H
  · iframe Hsi HD Ht H
  imodintro
  iunfold RestDBwFN
  iframe Hfl
  iunfold RestDBwN
  iexact H

/-- The machine's roots, from the lent form. -/
theorem restDBwFNL_si (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (NR : WalAbs → IProp GF) (w : WalAbs) (L : GooseLocalGS GF) (d : DA) (x : ProbeW) :
    RestDBwFNL c img eqD NR w L d x ⊢ □ ∃ R0 : Roots, osSharedInv (L := atCtxD L) R0 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold RestDBwFNL at H
  icases H with ⟨H, -⟩
  iunfold RestDBwP at H
  icases H with ⟨-, ⟨%R0, %jd, %hd, %om, %os, %M, %E, -, -, -, -, Hroot⟩, -⟩
  iunfold dataRootW at Hroot
  icases Hroot with ⟨-, -, #Hsi, -⟩
  imodintro; iexists R0; iexact Hsi

/-- **A crash while the directory is lent**: the next generation has the member's rest form, no window open. -/
theorem restDBwFNL_crash [HasExt idIssueExt] (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (NR NR' : WalAbs → IProp GF) (w : WalAbs) (hnr : NR w ⊢ NR' w) (d : DA) (x : ProbeW) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDBwFNL c img eqD NR w L d x -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBwFN c img eqD NR' w L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDBwFNL at HR
  icases HR with ⟨HR, Hf⟩
  imod restDBwP_crash Q L L' V' c img eqD (fun h => h) noWin noWin False
    (fun _ _ h hu => (hu h).elim) (fun _ => rfl) (rmLawWN NR w d) (rmLawWN NR' w d)
    (rmLawWN NR' w d.removed) d R hfs hdf $$ Himg [] [] HR Hin Hic with (H | ⟨%hF, -⟩)
  · iintro !> %k H
    iunfold rmLawWN at H; iunfold rmLawWN
    icases H with ⟨%h1, (%h2 | Hn)⟩
    · isplitr; · ipureintro; exact h1
      ileft; ipureintro; exact h2
    · isplitr; · ipureintro; exact h1
      iright; iapply hnr $$ Hn
  · iintro !> %k H
    iapply rmLawWN_mono NR' w d d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ H
  rotate_left
  · exact hF.1.elim
  imodintro
  iunfold RestDBwFN
  isplitl [H]
  · iunfold RestDBwN; iexact H
  ihave Hf : floorRestWN (hG := ⟨G, atCtxD L'⟩) c NR w d $$ [Hf]
  · iExactEq Hf; rfl
  iunfold floorRestWN at Hf; iunfold floorRestWN
  icases Hf with ⟨%γf0, (Hret | ⟨Hret, Hn⟩), Hreg⟩
  · iexists γf0; iframe Hreg; ileft; iexact Hret
  · iexists γf0; iframe Hreg; iright; iframe Hret; iapply hnr $$ Hn

end lend

end Skel
end etcd_dist
end EtcdGrove
end Perennial
