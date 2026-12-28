/-
**The snapshot directory's keep with its crash reader, and the carve's producers** (row 6b-2, 2026-12-19, #98;
ledger "row 6 stage 6b-2"). Untrusted: defs-tier definitions and proved lemmas.

After the carve (`snap.snapDirOwnAtC`, `snapDirInvK`'s open arm) the snapshot directory's invariant holds no claim on
the defragmentation's temporary names (`backend.defragTmpList`) once a restart's prefix has ended, so a crash reader of
the invariant (the crash law, `snapDir_crashRaw*`) needs them from their crash home, codex-1's gate (`tmpGate`/`tmpRow`,
`SnapDirTmp.lean`), through its boxed reader at the invariant's own marker `γl`:

* `snapDirKeepR sd γd img Rm`: `snapDirKeep`'s body with that reader (`□ (snapDirOpen γl -∗ tmpAccess L sd)`), what a
  crash frame keeps; `snapDirKeep` (bare) stays for the plain first start's keep row, whose snapshot part is never read
  at a crash;
* `snapDirPublish_tmp`: codex-1's `tmpPublish` is the restart prefix's publication (`snapDirPublish`) at
  `C := tmpCell L sd`, through the adapter `snapPart L J (.except xs) 1 h ⊣⊢ snap.snapDirNamesX xs J h`;
* `snapDirOwnAt_carve`: the whole claim is the carved one and the defragmentation cell's names (`snap.defragTmpOwn`),
  for the first starts (codex-1's `carveIdle`, over `onFs`);
* `defragTmpOwn_cell`: the names put in an active gate (codex-1's `idleToCell`, boxed), for a crash-mode first start.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirTmp

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The snapshot directory's invariant with its crash token and crash reader** (exclusive; row 6b-2): `snapDirKeep`'s
body and codex-1's boxed reader of the defragmentation names' crash home at the invariant's marker `γl`, what the crash
law needs of the open arm (`keepInput_keepR`). -/
def snapDirKeepR (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) : IProp GF :=
  iprop(∃ γt γk γl γh : GName, inv (snapDirNh γh) (snapDirInvK sd γd γt γk γl γh img Rm) ∗ token γk ∗
    □ (snapDirOpen γl -∗ snapCrash.tmpAccess hG.goose_localGS sd))

/-- The bare handle of a kept invariant (`snapDirKeep_handle`'s). -/
theorem snapDirKeepR_handle (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirKeepR (GF := GF) sd γd img Rm ⊢ snapDirInvB sd γd img Rm ∗ snapDirKeepR sd γd img Rm := by
  unfold snapDirKeepR snapDirInvB
  iintro ⟨%γt, %γk, %γl, %γh, #Hi, Ht, #Ha⟩
  isplitr
  · iexists γt, γk, γl, γh; iexact Hi
  · iexists γt, γk, γl, γh; iframe Hi Ht Ha

/-- The keep without its reader. -/
theorem snapDirKeepR_bare (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirKeepR (GF := GF) sd γd img Rm ⊢ snapDirKeep sd γd img Rm := by
  unfold snapDirKeepR snapDirKeep
  iintro ⟨%γt, %γk, %γl, %γh, #Hi, Ht, -⟩
  iexists γt, γk, γl, γh; iframe Hi Ht

/-- A keep whose names' crash home is already active (a crash-mode first start: `defragTmpOwn_cell`): the reader needs
no marker. -/
theorem snapDirKeepR_of_keep (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    snapDirKeep (GF := GF) sd γd img Rm ∗ □ snapCrash.tmpAccess hG.goose_localGS sd ⊢
      snapDirKeepR sd γd img Rm := by
  unfold snapDirKeepR snapDirKeep
  iintro ⟨⟨%γt, %γk, %γl, %γh, #Hi, Ht⟩, #Ha⟩
  iexists γt, γk, γl, γh; iframe Hi Ht
  iintro !> -
  iexact Ha

/-- (row 6b-2) **The prefix's capability can be dropped**: the publication gives `C`, which is affine. For the crash
paths that build the defragmentation cell closed. -/
theorem snapDirPre_emp (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) (C : IProp GF) :
    snapDirPre (GF := GF) sd γd img Rm C ⊢ snapDirPre sd γd img Rm iprop(emp) := by
  unfold snapDirPre snapDirPublish
  iintro ⟨%γt, %γk, %γl, %γh, %J, %h, #Hi, Hh, Hl, Ht, Hp⟩
  iexists γt, γk, γl, γh, J, h
  iframe Hi Hh Hl Ht
  iintro %E %h' %hT %hS Hl' Hn
  imod Hp $$ %E %h' %hT %hS Hl' Hn with ⟨#Ho, -, Hr⟩
  imodintro
  iframe Ho Hr

/-- (row 6b-2) `snapDirPre_emp` at some capability. -/
theorem snapDirPre_ex_emp (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : SnapRel GF) :
    (∃ C : IProp GF, snapDirPre (GF := GF) sd γd img Rm C) ⊢ snapDirPre sd γd img Rm iprop(emp) := by
  iintro ⟨%C, H⟩
  iapply snapDirPre_emp sd γd img Rm C $$ H

end keep

/-- (row 6b-2) A namespace outside two others is in the mask without them (the prefix's end's mask facts at a
caller's mask, `snapDirPre_open`'s `hT`/`hS`). -/
theorem ndot_sub_diff2 (a b c : String) (hab : a ≠ b) (hac : a ≠ c) :
    (↑(nroot .@ a) : CoPset) ⊆ ((⊤ : CoPset) \ ↑(nroot .@ b)) \ ↑(nroot .@ c) := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => ndot_ne_disjoint nroot hab q ⟨hq, hn⟩⟩,
    fun hn => ndot_ne_disjoint nroot hac q ⟨hq, hn⟩⟩

namespace etcd_dist.Skel

section claim
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]

/-- (row 6b-2) **codex-1's names part is `snap.snapDirNamesX`** at the program's instances. -/
theorem snapPart_namesX (L : GooseLocalGS GF) (ne : FsNoErrAll) (xs : List GoString) (J : Ino) (h : NamesH) :
    snapPart L J (.except xs) 1 h ⊣⊢ snap.snapDirNamesX (hG := ⟨G, L⟩) xs J h := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold snapPart snap.snapDirNamesX
  rw [onFs_some hfs]
  constructor
  · iintro ⟨Hn, %n, #Hlb, %hs⟩
    iexists n; iframe Hn Hlb
    ipureintro
    exact ⟨fun b hb ht K hk => (hs b hb K hk).1 ht, fun b hb K hk => (hs b hb K hk).2⟩
  · iintro ⟨%n, Hn, #Hlb, %hnd, %hshort⟩
    iframe Hn; iexists n; iframe Hlb
    ipureintro
    exact fun b hb K hk => ⟨fun ht => hnd b hb ht K hk, hshort b hb K hk⟩

/-- (2026-12-28) The carve keeps what `.touch` names. -/
theorem restrict_touch (h : NamesH) (J : Ino) :
    (h.restrict J otherSnapNames).cur !! go!".touch" = h.cur !! go!".touch" := by
  have hm : otherSnapNames.Mem go!".touch" := by
    intro hb
    rcases List.mem_append.1 hb with hb | hb
    · exact bootSnap.touch_not_snapName _ hb rfl
    · exact (defragTmp_props hb).2.1 rfl
  exact restrictN_lookup _ _ _ hm

/-- (row 6b-2) **codex-1's publication is the restart prefix's** (`snapDirPublish`) at `C := tmpCell L sd`: its names
input and output read through `snapPart_namesX` (the carved names, `otherSnapNames`, are `.except (snapDirNames ++
defragTmpList)`), its mask bound `defragTmpN` is `snapTmpN`. -/
theorem snapDirPublish_tmp (L : GooseLocalGS GF) (ne : FsNoErrAll) (sd : GoString) (J : Ino) (γl : GName) :
    tmpPublish L sd J γl ⊢ snapDirPublish (hG := ⟨G, L⟩) sd J γl (tmpCell L sd) := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iintro Hpub
  iunfold snapDirPublish
  iintro %E %h %hT %hS Hl Hn
  ihave Hn := (snapPart_namesX L ne snap.snapDirNames J h).2 $$ Hn
  iunfold tmpPublish at Hpub
  imod Hpub $$ %E %h %hT %hS Hl Hn with ⟨#Ho, Hc, Hr⟩
  ihave Hr : snap.snapDirNamesX (hG := ⟨G, L⟩) (snap.snapDirNames ++ defragTmpList) J
      (h.restrict J otherSnapNames) $$ [Hr]
  · iapply (snapPart_namesX L ne (snap.snapDirNames ++ defragTmpList) J (h.restrict J otherSnapNames)).1
    iExactEq Hr; rfl
  imodintro
  iframe Hc
  isplitr
  · iunfold snapDirOpen; iexact Ho
  iexists h.restrict J otherSnapNames
  isplitr; · ipureintro; exact restrict_touch h J
  iexact Hr

/-- (row 6b-2) **The carve at the instances** (codex-1's `carveIdle`, #98): the whole claim is the carved claim at the
carved names' history and the defragmentation cell's names, each with half of the path and call shares. -/
theorem carveIdle [go.BasicIntoValInj] (L : GooseLocalGS GF) (sd : GoString) (J : Ino) (h : NamesH)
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

/-- (row 6b-2) **The defragmentation names in an active crash home** (codex-1's `idleToCell`, #98, its reader boxed):
the names go into a fresh `inv snapTmpN (tmpRow L J γ)`, idle; the reader of it, persistent, and the cell's ticket
(`tmpCell`) come out. For a crash-mode first start, whose invariant is allocated open. -/
theorem defragTmpOwn_cell [go.BasicIntoValInj] [GoLocalContext] [go.Semantics] (L : GooseLocalGS GF) (sd : GoString) (ne : FsNoErrAll) (E : CoPset) :
    letI : HeapGS .hasLC GF := ⟨G, L⟩
    snap.defragTmpOwn (GF := GF) sd ⊢ |={E}=> □ snapCrash.tmpAccess L sd ∗ tmpCell L sd := by
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  have hfs := theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := ne)
  unfold snap.defragTmpOwn
  rw [onFs_some hfs]
  iintro ⟨%R, %q, %qc, %J, %h, %n, #Hos, #Hsi, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩
  irevert Hp
  rw [← Qp.half_add_half q]
  iintro Hp
  icases (osPathS_frac R sd q.half q.half J).1 $$ Hp with ⟨Hp, Hp'⟩
  imod osPathS_persist (L := L) R sd _ J $$ Hp' with #Hpd
  imod ghostVar_alloc (none : Option (GoString × NamesH)) with ⟨%γ, Hg⟩
  icases (ghostVar_split_half γ 1 _).1 $$ Hg with ⟨Hg, Hg'⟩
  imod inv_alloc defragTmpN E (tmpRow L J γ) $$ [Hn Hg'] with #Hi
  · inext; iunfold tmpRow; iexists none; iframe Hg'
    isimp only [tmpContents]; iexists h
    iunfold snapPart; iframe Hn
    iexists n; iframe Hlb
    ipureintro
    exact fun b hb K hk => ⟨fun _ => hnd b hb K hk, hshort b hb K hk⟩
  imodintro
  isplitr
  · iintro !>
    iapply defragTmp_access L R sd J .discard γ defragTmpN ne defragTmpN_snap defragTmpN_shared
      $$ [$Hsi $Hpd $Hi]
  iunfold tmpCell
  iexists R, q.half, qc, J, γ
  iframe Hos Hsi Hp Hc Hi Hg

end claim

end etcd_dist.Skel

namespace snap

section carve
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (row 6b-2) **The carve** (`etcd_dist.Skel.carveIdle` over `onFs`): the snapshot directory's whole claim is the claim
without the defragmentation's temporary names and those names (`defragTmpOwn`), what a first start puts in the
directory's invariant (`snapDir_init`) and gives its defragmentation cell. -/
theorem snapDirOwnAt_carve (sd : GoString) (J : Fs.Ino) (h : Fs.NamesH) (E : CoPset) (hE : ↑Fs.osShN ⊆ E) :
    snapDirOwnAt (GF := GF) (snapDBPath sd) J h ⊢
      |={E}=> (∃ (J' : Fs.Ino) (h' : Fs.NamesH), snapDirOwnAtC (snapDBPath sd) J' h' ∗
        ⌜(∀ i, h.cur !! go!".touch" ≠ some (.file i)) → ∀ i, h'.cur !! go!".touch" ≠ some (.file i)⌝) ∗
        defragTmpOwn sd := by
  cases hc : backend.theFs GF with
  | none =>
    unfold snapDirOwnAt
    rw [backend.onFs_none hc]
    iintro H; iexfalso; iexact H
  | some c =>
    obtain ⟨S, ok, has, ne⟩ := c
    iintro Hd
    imod (etcd_dist.Skel.carveIdle (G := hG.goose_globalGS) (Sf := S) (Of := ok) (Hf := has)
      hG.goose_localGS sd J h ne E hE) $$ Hd with ⟨Hc, Ht⟩
    imodintro
    iframe Ht
    iexists J, h.restrict J etcd_dist.Skel.otherSnapNames
    iframe Hc
    ipureintro
    rw [etcd_dist.Skel.restrict_touch]; exact id

/-- (row 6b-2) **The defragmentation names into an active crash home, over `onFs`** (`etcd_dist.Skel.defragTmpOwn_cell`
without the cell's ticket): the boxed reader a crash-mode first start's keep needs (`snapDirKeepR_of_keep`). -/
theorem defragTmpOwn_access [go.Semantics] (sd : GoString) (E : CoPset) :
    defragTmpOwn (GF := GF) sd ⊢ |={E}=> □ snapCrash.tmpAccess hG.goose_localGS sd := by
  cases hc : backend.theFs GF with
  | none =>
    unfold defragTmpOwn
    rw [backend.onFs_none hc]
    iintro H; iexfalso; iexact H
  | some c =>
    obtain ⟨S, ok, has, ne⟩ := c
    iintro Hd
    imod (etcd_dist.Skel.defragTmpOwn_cell (G := hG.goose_globalGS) (Sf := S) (Of := ok) (Hf := has)
      hG.goose_localGS sd ne E) $$ Hd with ⟨#Ha, -⟩
    imodintro
    iexact Ha

/-- (row 6b-2) The carve from the claim at some directory and history (`snapDirOwn`). -/
theorem snapDirOwn_carve [go.Semantics] (sd : GoString) (E : CoPset) (hE : ↑Fs.osShN ⊆ E) :
    snapDirOwn (GF := GF) (snapDBPath sd) ⊢
      |={E}=> (∃ (J' : Fs.Ino) (h' : Fs.NamesH), snapDirOwnAtC (snapDBPath sd) J' h' ∗ snapTouchOwn h') ∗
        defragTmpOwn sd := by
  cases hc : backend.theFs GF with
  | none =>
    unfold snapDirOwn snapDirOwnAt
    iintro ⟨%J, %h, Hd, -⟩
    rw [backend.onFs_none hc]
    iexfalso; iexact Hd
  | some c =>
    unfold snapDirOwn
    iintro ⟨%J, %h, Hd, %ht⟩
    imod snapDirOwnAt_carve sd J h E hE $$ Hd with ⟨⟨%J', %h', Hd, %ht'⟩, Ht⟩
    imodintro
    iframe Ht
    iexists J', h'
    iframe Hd
    iapply snapTouchOwn_none (by rw [hc]; rfl) h' (ht' ht)

end carve

end snap

end Perennial.EtcdGrove
