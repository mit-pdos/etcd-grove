/- Lean-first (no Rocq counterpart).

# `cut`'s client update at the rename (W2, `notes/wal-fsext-plan.md`, "W2 implementation log")

`walCut_osAUnc`: the atomic update `cut` gives `os.Rename.specFileSnc` for the rename of the
pipeline's `tmp` (its claim `(j, .only [tmp], ht)`, the program's) onto the free `.wal` name `bt` of
the WAL directory `j` (the claim `(j, .except X, hj)`, the program's half and the invariant's, the
key `walDirKey dir j X`). The program keeps a quarter of its half of the WAL claim in the update
(`walCutP`), to agree with the invariant's at the opening; the call gets the other quarter.

* *Opening* (with the generation's `notCrashed`): opens `walInv`, finds the key's claim (`DirKeysOk`:
  once among the invariant's), agrees with the program's, hands out the invariant's half with the
  quarter.
* *Abort*, or a commit with no effect: closed again; the program's resources back.
* *Commit* (the rename logged at `x` by a call begun at `s0`): the WAL state is unchanged; no cut is
  pending (`walCut_agree`), and the flag goes to `some dir` (`walCut_begin`); the tail record gives the
  WAL `d`, its layout `lay` and old tail `g0` (`walTailsRes_cut`), which the program's copy matches
  (`H`, the metadata, the cuts, the old tail's inode); the old tail's halves agree with the
  program's (synced and truncated: its bytes the stream's, durable); the new segment's inode is no
  layout's (`laysResF_ino_ne`). The invariant takes half of the new claim, the new segment's
  halves (`laysResF_cut`), the layout `cutLay lay |H| g wr` (`cutCommit_pure`), the tail record moved
  to the new segment (`tailG_cut`, `tailZeros_cut`, `tailBound_cut`), the old tail's program halves
  deposited and the new segment and claim out of `walParked` (`walParked_cut`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutAuLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateAu
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Handle
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutHdrStream

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section pure
variable [GooseExts]

/-- The tail's stream with a cut at the end, as the layout's. -/
theorem tailStream_cut (Mr : WalMarshal) (d : WalDur) (cuts : List Nat) :
    tailStream Mr d.H d.metadata (cuts ++ [d.H.length]) =
      segStream walCodec Mr d (cuts ++ [d.H.length]) (cuts.length + 1) := by
  rw [tailStream_eq]; simp

end pure

section au
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- A quarter. -/
abbrev qQuarter : Qp := (1 : Qp).half.half

/-- **What `cut` holds for the rename's update**: the directory's key, the tail's key and the
program's half of the tail record (history `H`, metadata `md`, cuts, write position `wr0`, old tail
`i0`), a quarter of the WAL claim (the call has another), a quarter of the pipeline file's claim (the
call has the program's other half; the invariant the last quarter, `tmpHalf`), the parking flag (`false`) and the pending-cut flag (`none`), the handle's record of
what is out (`o`: the directory's claim among it, `walCut_osAUnc`'s `hoD`), the program's halves of
the old tail, the new segment `g` whole, and the facts that the history is synced and the WAL named. -/
def walCutP (dir : GoString) (j : Ino) (X : List GoString) (hj : NamesH) (tmp : GoString)
    (ht : NamesH) (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat)
    (wr0 : Nat) (i0 : Ino) (m0 : OsMeta) (bs0 : List ByteG) (g : SegG) (o : WalOut) (w : Loc) (i : Nat) :
    IProp GF :=
  iprop(walDirKey (W := W) dir i j X ∗ walTailKey (W := W) dir γ ∗
    tailVar (W := W) γ ((H, md, cuts, wr0, i0, none) : TailG) ∗
    osNames j (.except X) (DFrac.own qQuarter) hj ∗ osNames j (.only [tmp]) (DFrac.own qTmpI) ht ∗
    walParkFrag (W := W) false ∗ walOutFrag (W := W) o ∗ walCutFrag (W := W) none ∗
    osMeta i0 (DFrac.own (1 : Qp).half) m0 ∗ osBytes i0 0 (DFrac.own (1 : Qp).half) bs0 ∗
    osMeta g.ino (DFrac.own 1) g.om ∗ osBytes g.ino 0 (DFrac.own 1) g.bs ∗
    walOpenWCI (W := W) w dir i ∗ walSyncedLb (W := W) dir i H.length ∗ walNamed (W := W) dir i)

/-- **What `cut` gets from the rename's update**: with no effect, what it held; after the commit
(logged at `x` by a call begun at `s0`), the claims' new histories (a quarter of the pipeline's,
a quarter of the WAL's), the keys, the tail record at the new segment (the cut at `|H|`, written up to
`wr`), the flags (a cut pending in `dir`), the record of what is out (the old tail put back, the
new segment out), the new segment's other halves. The handle retains an eighth of the incarnation
map and can be reconstructed once directory sync returns its full quarter. -/
def walCutQ (dir : GoString) (j : Ino) (X : List GoString) (hj : NamesH) (tmp : GoString)
    (ht : NamesH) (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat)
    (wr0 : Nat) (i0 : Ino) (m0 : OsMeta) (bs0 : List ByteG) (g : SegG) (o : WalOut) (w : Loc) (i : Nat)
    (bt : GoString) (wr : Nat) : Option (Nat × Nat) → IProp GF
  | none => walCutP (W := W) dir j X hj tmp ht γ H md cuts wr0 i0 m0 bs0 g o w i
  | some (x, s0) => iprop(
      osNames j (.only [tmp]) (DFrac.own qTmpI)
        (ht.log x (renFileEnt j tmp j bt g.ino hj s0) (GMap.delete tmp ht.cur)) ∗
      osNames j (.except X) (DFrac.own qQuarter) (cutClaim j X hj tmp bt g.ino x s0).2.2 ∗
      walDirKey (W := W) dir i j X ∗ walTailKey (W := W) dir γ ∗
      tailVar (W := W) γ ((H, md, cuts ++ [H.length], wr, g.ino, none) : TailG) ∗
      walParkFrag (W := W) false ∗ walOutFrag (W := W) ((o.delSeg i0).addSeg g.ino) ∗
      walCutFrag (W := W) (some dir) ∗ osMeta g.ino (DFrac.own (1 : Qp).half) g.om ∗ osBytes g.ino 0 (DFrac.own (1 : Qp).half) g.bs ∗
      ∃ I, walIncE (W := W) I ∗ ⌜incOf I dir = i⌝ ∗
        (walIncQ (W := W) I -∗ walOpenWCI (W := W) w dir i))

/-- A tail record's halves, both updated. -/
private theorem tailVar_upd (γ : GName) (a1 a2 b : TailG) :
    ⊢ tailVar (W := W) γ a1 -∗ tailVar (W := W) γ a2 ==∗ tailVar (W := W) γ b ∗ tailVar (W := W) γ b := by
  letI := walAllG (W := W)
  unfold tailVar
  iintro H1 H2
  iapply ghostVar_update_halves $$ H1 H2

/-- Two parts of an `OsMeta` agree. -/
private theorem osMeta_agree' (i : Ino) (dq1 dq2 : DFrac) (m1 m2 : OsMeta) :
    ⊢@{IProp GF} osMeta i dq1 m1 -∗ osMeta i dq2 m2 -∗ ⌜m1 = m2⌝ := by
  unfold osMeta
  iintro H1 H2
  icases gElem_valid_2 _ _ _ _ _ _ _ $$ H1 H2 with %hv
  ipureintro; exact hv.2

/-- **`cut`'s update for `os.Rename.specFileSnc`** (see the file header). The program's premises, over
its copy of the WAL (`H`, `md`, `cuts`): `tmp` one of the claim's left-out names; the cuts below
`|H|`; the old tail at the `.wal` name `nm0`; `bt` free, a `.wal` name past `nm0` with an index past
the history's; the old tail's bytes as many as its stream's and its size (durable: the invariant's, synced, `lastSeg_synced_durable`); the new segment's
records' fit (`hfitH`: the headers'; the old records' is the invariant's, `WalAbsD.fit`), its
bytes its headers' frames (`wr` bytes) then zeros, durable, its `OsMeta` sized to them, named `bt`. -/
theorem walCut_osAUnc (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (j : Ino) (X : List GoString) (hj : NamesH) (tmp : GoString) (ht : NamesH)
    (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (wr0 : Nat) (i0 : Ino)
    (m0 : OsMeta) (bs0 : List ByteG) (g : SegG) (o : WalOut) (w : Loc) (i : Nat) (bt nm0 : GoString)
    (wr sq ix : Nat)
    (hoD : (j, NameSet.except X) ∈ o.D) (htmpX : tmp ∈ X) (hcuts : ∀ b ∈ cuts, b < H.length)
    (hcpos : walCutPos (H.map WalOpG.toM) H.length ∧ 0 < H.length)
    (hnm0 : walNameP nm0 = true ∧ hj.cur !! nm0 = some (.file i0))
    (hbt : bt = walFileName sq ix ∧ walLastIdx (H.map WalOpG.toM) + 1 ≤ ix ∧ go.GoStringLt nm0 bt ∧
      ix < 2 ^ 64)
    (hsq : ∃ sq0 ix0, nm0 = walFileName sq0 ix0 ∧ sq = sq0 + 1)
    (hbtw : walNameP bt = true) (hcur : hj.cur !! bt = none)
    (hbs0 : bs0.length = (tailStream Mr H md cuts).length ∧ bs0.length = m0.size)
    (hm0x : m0.lo = m0.size ∧ m0.hi = m0.size) (hm0z : ∀ z, m0.zf = some z → m0.size ≤ z)
    (hwr : wr = (tailStream Mr H md (cuts ++ [H.length])).length)
    (hbs : g.bs = (tailStream Mr H md (cuts ++ [H.length]) ++
      List.replicate (g.bs.length - wr) 0).map durB ∧ wr ≤ g.bs.length)
    (hmeta : g.om.size = g.bs.length ∧ g.om.cut = none ∧ g.om.lo = g.bs.length ∧
      g.om.hi = g.bs.length)
    (hfitH : RecsFit walCodec (chainRecs walCodec (tailCrc Mr H md cuts)
      (cutHdrDs Mr md (walLastHS (H.map WalOpG.toM)))))
    (hz : g.bs.length - wr = 0 ∨ 8 ≤ g.bs.length - wr) (hgname : g.name = bt) (hgbs : g.bs ≠ [])
    (htw : tmp ∈ walTmps) :
    ⊢ walInv (W := W) walCodec Mr R jr r -∗
      walCutP (W := W) dir j X hj tmp ht γ H md cuts wr0 i0 m0 bs0 g o w i -∗
      osAUnc iprop(osNames j (.only [tmp]) (DFrac.own (1 : Qp).half) ht ∗
          osNames j (.except X) (DFrac.own ((1 : Qp).half + qQuarter)) hj)
        (renFileOut j j g.ino (.only [tmp]) (.except X) tmp bt ht hj (DFrac.own (1 : Qp).half)
          (DFrac.own ((1 : Qp).half + qQuarter)))
        (walCutQ (W := W) dir j X hj tmp ht γ H md cuts wr0 i0 m0 bs0 g o w i bt wr) := by
  iintro #Hinv HP
  iapply osAUnc_coiter _ _ _ (walCutP (W := W) dir j X hj tmp ht γ H md cuts wr0 i0 m0 bs0 g o w i) $$ [] HP
  iintro !> HP
  unfold osAUncPre
  iintro Hnc
  imod walInv_open walCodec Mr R jr r osAuMask walN_sub_au $$ Hinv Hnc with ⟨Hb, Hnc, Hcl⟩
  rw [show osAuMask \ (↑walN : CoPset) = walAuMask from rfl]
  icases Hb with ⟨%s, Hb⟩
  unfold walCutP
  icases HP with ⟨#Hkey, Hk, Hv, Hq, Ht, Hpf, Ho, Hcf, Hm0, Hb0, Hmg, Hbg, Hwc, #Hsy, #Hnd⟩
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl0, #Hcm, Hlays, %Hok, %Hco, ⟨%CR, Hcra, %Hcro⟩,
    Htl, %Han, %Hnm, Hpk, ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  icases walDirKey_lookupWC K w dir i j X $$ Hdk Hkey Hwc with %HK
  obtain ⟨lay1, hj1, hl1, hj1j, hjjr, hXw, honce, hcoh, hexcl⟩ := Hdko.1 dir j X HK
  obtain ⟨l1, l2, hcl, hn1, hn2⟩ := honce
  subst hcl
  -- the pipeline file's claim: the invariant's quarter (`tmpHalf`) with the program's
  ihave ⟨Hth, Hpkc⟩ := walParked_tmpAcc (L := hG.goose_localGS) Ls _ F dir lay1 hl1 j hj1j tmp htw $$ Hpk
  iunfold tmpHalf at Hth
  icases Hth with ⟨%ht1, %n0, Hti, #Hn0, %hft⟩
  icases osNames_agree j (.only [tmp]) _ _ ht1 ht $$ Hti Ht with %Hht
  subst ht1
  ihave Ht := (osNames_halfQ (L := hG.goose_localGS) j (.only [tmp]) ht).2 $$ [Hti Ht]
  · iframe Hti Ht
  icases (osClaims_split _ _ _ _).1 $$ Hcl0 with ⟨Hl1, Hα, Hl2⟩
  icases osNames_agree j (.except X) _ _ hj1 hj $$ Hα Hq with %Hhj
  subst Hhj
  ihave Hw := (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).2 $$ [Hα Hq]
  · iframe Hα Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ walAuMask from
    Std.LawfulSet.empty_subset)) with Hcl'
  imodintro
  isplitl [Ht Hw]
  · iframe Ht Hw
  iframe Hnc
  isplit
  · -- abort
    iintro ⟨Ht, Hw⟩
    icases (osNames_halfQ (L := hG.goose_localGS) j (.only [tmp]) ht).1 $$ Ht with ⟨Hti, Ht⟩
    ihave Hpk := Hpkc $$ [Hti]
    · iunfold tmpHalf; iexists ht, n0; iframe Hti Hn0; ipureintro; exact hft
    icases (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hw with ⟨Hα, Hq⟩
    imod Hcl'
    imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
    · iexists s
      iexists Ls, l1 ++ (j, NameSet.except X, hj1) :: l2, n, F
      iframe Hg Hcm Hlays Htl Hpk
      isplitr
      · ipureintro; exact Har
      isplitl [Hl1 Hα Hl2]
      · iapply (osClaims_split _ _ _ _).2
        iframe Hl1 Hα Hl2
      isplitr
      · ipureintro; exact Hok
      isplitr
      · ipureintro; exact Hco
      isplitl [Hcra]
      · iexists CR
        iframe Hcra
        ipureintro; exact Hcro
      isplitr
      · ipureintro; exact Han
      isplitr
      · ipureintro; exact Hnm
      isplitl [Hdk Hcp]
      · iexists K, cp
        iframe Hdk Hcp
        ipureintro; exact Hdko
      iframe Hnms; ipureintro; exact ⟨HAt, Hbd⟩
    imodintro
    dsimp only
    iframe Hkey Hk Hv Hq Ht Hpf Ho Hcf Hm0 Hb0 Hmg Hbg Hwc Hsy Hnd
  · iintro %o Hβ
    rcases o with _ | ⟨x, s0⟩
    · -- no effect: as the abort
      unfold renFileOut
      simp only [logOut, claimOut]
      icases Hβ with ⟨-, Ht, Hw⟩
      icases (osNames_halfQ (L := hG.goose_localGS) j (.only [tmp]) ht).1 $$ Ht with ⟨Hti, Ht⟩
      ihave Hpk := Hpkc $$ [Hti]
      · iunfold tmpHalf; iexists ht, n0; iframe Hti Hn0; ipureintro; exact hft
      icases (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hw with ⟨Hα, Hq⟩
      imod Hcl'
      imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists Ls, l1 ++ (j, NameSet.except X, hj1) :: l2, n, F
        iframe Hg Hcm Hlays Htl Hpk
        isplitr
        · ipureintro; exact Har
        isplitl [Hl1 Hα Hl2]
        · iapply (osClaims_split _ _ _ _).2
          iframe Hl1 Hα Hl2
        isplitr
        · ipureintro; exact Hok
        isplitr
        · ipureintro; exact Hco
        isplitl [Hcra]
        · iexists CR
          iframe Hcra
          ipureintro; exact Hcro
        isplitr
        · ipureintro; exact Han
        isplitr
        · ipureintro; exact Hnm
        isplitl [Hdk Hcp]
        · iexists K, cp
          iframe Hdk Hcp
          ipureintro; exact Hdko
        iframe Hnms; ipureintro; exact ⟨HAt, Hbd⟩
      imodintro
      dsimp only [walCutQ, walCutP]
      iframe Hkey Hk Hv Hq Ht Hpf Ho Hcf Hm0 Hb0 Hmg Hbg Hwc Hsy Hnd
    · imod Hcl'
      unfold renFileOut
      simp only [logOut, claimOut]
      icases Hβ with ⟨⟨%hls, Hlog⟩, Htn, Hwn⟩
      unfold osLogged
      icases Hlog with ⟨%hsx, -, -⟩
      simp only [renFileEnt] at hsx
      icases (osNames_frac j (.except X) (1 : Qp).half qQuarter _).1 $$ Hwn with ⟨Hαn, Hqn⟩
      -- the pipeline file's claim: its invariant quarter back at the new history (the name absent)
      icases (osNames_halfQ (L := hG.goose_localGS) j (.only [tmp]) _).1 $$ Htn with ⟨Htni, Htn⟩
      ihave Hpk := Hpkc $$ [Htni]
      · iunfold tmpHalf; iexists _, n0; iframe Htni Hn0; ipureintro
        refine HistFoP.log hft x _ _ (fun b hb _ _ J => ?_)
        have e : b = tmp := List.mem_singleton.1 hb
        subst e
        rw [GMap.lookup_delete]
        nofun
      -- no cut pending; the flag to `dir`
      icases walCut_agree cp none $$ Hcp Hcf with %Hcpn
      subst Hcpn
      -- the tail record: the WAL, its layout and old tail, as the program has them
      icases walTailsRes_cut walCodec Mr s Ls F dir γ _ $$ Htl Hk Hv with
        ⟨%d, %lay, %g0, %htp, Hk, Hv, Hvi, Htlk⟩
      obtain ⟨hd, hl, hg0, Htg⟩ := htp
      simp only [tailG, Prod.mk.injEq] at Htg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hF0⟩ := Htg
      rw [hl1] at hl; cases hl
      -- the WAL: synced, named
      obtain ⟨hW1, hW2, hW3, hW4, hW5, hW6⟩ := Hok
      obtain ⟨lay2, nm, hj2, hl2, hA, hjr2, hnm2, hc2, habs, hcr⟩ := hW1 dir d hd
      rw [hl1] at hl2; cases hl2
      icases walGhost_synced s w dir i _ $$ Hg Hwc Hsy with ⟨%hsyn, Hg, Hwc⟩
      icases walGhost_named s w dir i $$ Hg Hwc Hnd with ⟨%hnmd, Hg, Hwc⟩
      have hm : d.m = d.H.length := Nat.le_antisymm habs.synced.1 (hsyn d hd)
      -- the old tail's halves agree with the program's
      obtain ⟨pre, hs⟩ := List.getLast?_eq_some_iff.1 hg0
      have hg0m : g0 ∈ lay1.segs := by rw [hs]; simp
      have hsr : segResF (GF := GF) F g0 = segRes (GF := GF) g0 := by unfold segResF; rw [← hF0]
      icases (laysResF_del F Ls dir lay1 hl1).1 $$ Hlays with ⟨Hsegs, Hrest⟩
      rw [hs]
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsegs with ⟨Hpre, Hlast⟩
      icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Hlast with Hlast
      rw [hsr]
      unfold segRes
      icases Hlast with ⟨Hmi, Hbi⟩
      icases osMeta_agree' g0.ino _ _ g0.om m0 $$ Hmi Hm0 with %hm0
      have hlen0 : g0.bs.length = bs0.length := by
        rw [hbs0.2, ← hm0]; exact ((habs.metas g0 hg0m).1).symm
      have hex0 : SegExact g0 :=
        ⟨by rw [hm0, hlen0, hbs0.2]; exact hm0x.1, by rw [hm0, hlen0, hbs0.2]; exact hm0x.2⟩
      icases osBytes_agree g0.ino _ _ 0 g0.bs bs0 hlen0 $$ Hbi Hb0 with %hb0
      have hlast0 : g0.bs = (segStream walCodec Mr d lay1.cuts lay1.cuts.length).map durB :=
        lastSeg_synced_durable habs hg0 hm (by rw [hlen0, hbs0.1, tailStream_eq])
      ihave Hlays := (laysResF_del F Ls dir lay1 hl1).2 $$ [Hpre Hmi Hbi Hrest]
      · iframe Hrest
        rw [hs]
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
        iframe Hpre
        iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
        rw [hsr]
        unfold segRes
        iframe Hmi Hbi
      -- the new segment: no layout's
      obtain ⟨y, ys, hgbs'⟩ : ∃ y ys, g.bs = y :: ys := by
        cases hb : g.bs with
        | nil => exact absurd hb hgbs
        | cons y ys => exact ⟨y, ys, rfl⟩
      rw [hgbs']
      icases laysResF_ino_ne F Ls g.ino g.om y ys $$ Hlays Hmg Hbg with ⟨%hino, Hlays, Hmg, Hbg⟩
      icases (osMeta_halves g.ino g.om).1 $$ Hmg with ⟨Hm1, Hm2⟩
      icases (osBytes_halves g.ino 0 (y :: ys)).1 $$ Hbg with ⟨Hb1, Hb2⟩
      -- the pure facts
      have hwr' := hwr; rw [tailStream_cut] at hwr'
      have hbs' := hbs; rw [tailStream_cut] at hbs'
      have hc' : ∀ c1 ∈ l1 ++ l2, c1 ≠ cutClaim j X hj1 tmp bt g.ino x s0 := by
        intro c1 hc1 he
        have hbX : bt ∉ X := fun h => by rw [hXw bt h] at hbtw; cases hbtw
        have hmem : c1 ∈ l1 ++ (j, NameSet.except X, hj1) :: l2 := by
          rcases List.mem_append.1 hc1 with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have hne : c1 ≠ (j, NameSet.except X, hj1) := by
          rintro rfl
          rcases List.mem_append.1 hc1 with h | h
          · exact hn1 h
          · exact hn2 h
        subst he
        exact hexcl _ hmem hne rfl bt hbtw hbX
      have hfit : RecsFit walCodec (recsOfSegs walCodec Mr d.metadata
          (segsOf (histM d) (lay1.cuts ++ [d.H.length]))) := by
        have := allRecs_cut Mr d.H d.metadata lay1.cuts (habs.cuts.2.1.imp Nat.le_of_lt)
          (fun b hb => Nat.le_of_lt (hcuts b hb))
        unfold allRecs at this
        rw [show histM d = histN d.H from rfl, this]
        intro r hr
        rcases List.mem_append.1 hr with h | h
        · exact habs.fit r h
        · exact hfitH r h
      obtain ⟨hok', hco', hcro', han', hnm', hdko'⟩ := cutCommit_pure (x := x) (s0 := s0)
        ⟨hW1, hW2, hW3, hW4, hW5, hW6⟩ Hco Hcro Han.1 Han.2 Hnm Hdko HK hd hl1 hg0
        ⟨l1, l2, rfl, hn1, hn2⟩ hm (hnmd d hd) hlast0 hex0
        (fun z hz => by rw [hm0] at hz ⊢; exact hm0z z hz) hcuts
        ⟨(walCutPos_normH _ _).2 hcpos.1, hcpos.2⟩ hnm0
        ⟨hbt.1, by rw [show histM d = histN d.H from rfl, histN, walLastIdx_normH]; exact hbt.2.1, hbt.2.2⟩ hsq hbtw hcur hwr' hbs' hmeta hfit hz
        hino hgname htmpX (Nat.le_trans (Nat.le_max_right _ _) hls) hsx
      -- the tail record moved, the flag, the parked halves
      imod tailVar_upd γ _ _ (tailG d (cutLay lay1 d.H.length g wr) g.ino none) $$ Hv Hvi with ⟨Hv, Hvi⟩
      ihave Htl := Htlk $$ %(cutLay lay1 d.H.length g wr) %g %(GMap.delete g.ino F) [] [Hvi]
      · ipureintro
        refine ⟨cutLay_last _ _ _ _, tailZeros_cut _ _ _ _, tailBound_cut _ _ _ _ _ _ hwr', ?_⟩
        refine ⟨fun k la hk hla g' hg' => GMap.lookup_delete_ne _ (hino g' (mem_segsAll hla hg')).symm, ?_, rfl⟩
        intro i hi
        by_cases e : i = g.ino
        · exact Or.inl e
        · rw [GMap.lookup_delete_ne _ (Ne.symm e)] at hi
          refine Or.inr ⟨hi, fun e0 => ?_⟩
          subst e0; exact hi hF0.symm
      · rw [GMap.lookup_delete_eq]; iexact Hvi
      -- Pin the zero tail in the very incarnation held by this cut.
      icases walOpenWCI_incQ w dir i $$ Hwc with ⟨%I, HI, %hI, Hwc⟩
      imod walTailsRes_mintClean walCodec Mr s (<[dir := cutLay lay1 d.H.length g wr]> Ls)
        (GMap.delete g.ino F) dir I
        ⟨_, GMap.lookup_insert _ _ _, tailZeros_cut _ _ _ _⟩ $$ Htl HI with ⟨Htl, #Hclean, HI⟩
      imod walCut_begin dir I $$ Hcp Hcf HI Hclean with ⟨Hcp, Hcf, HI⟩
      ihave Hp0 : segResP g0 $$ [Hm0 Hb0]
      · unfold segResP
        iexists m0, bs0
        iframe Hm0 Hb0
        ipureintro; exact hlen0.symm
      imod walParked_cut Ls l1 l2 (j, NameSet.except X, hj1)
        (cutClaim j X hj1 tmp bt g.ino x s0) dir lay1 g0 g d.H.length wr F o hl1 hg0 hW3 hino
        ⟨rfl, rfl⟩ hoD hF0.symm (fun b hb => GMap.lookup_insert_ne _ _ (fun e => by
          subst e; rw [hbtw] at hb; cases hb)) $$ Hpk Ho Hp0 with ⟨Hpk, Ho⟩
      imod Hcl $$ [Hg Hl1 Hαn Hl2 Hlays Hm1 Hb1 Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists <[dir := cutLay lay1 d.H.length g wr]> Ls,
          replClaim (j, NameSet.except X, hj1) (cutClaim j X hj1 tmp bt g.ino x s0)
            (l1 ++ (j, NameSet.except X, hj1) :: l2), n, GMap.delete g.ino F
        iframe Hg Hcm
        isplitr
        · ipureintro; exact Har
        isplitl [Hl1 Hαn Hl2]
        · rw [replClaim_split hn1 hn2]
          iapply (osClaims_split _ _ _ _).2
          iframe Hl1 Hl2
          dsimp only [cutClaim]
          iexact Hαn
        isplitl [Hlays Hm1 Hb1]
        · iapply laysResF_cut F Ls dir lay1 d.H.length g wr hl1 hino
          iframe Hlays
          unfold segRes
          rw [hgbs']
          iframe Hm1 Hb1
        isplitr
        · ipureintro; exact hok'
        isplitr
        · ipureintro; exact hco'
        isplitl [Hcra]
        · iexists CR
          iframe Hcra
          ipureintro; exact hcro'
        iframe Htl
        isplitr
        · ipureintro; exact ⟨han', Han.2⟩
        isplitr
        · ipureintro; exact hnm'
        isplitl [Hpk]
        · rw [replClaim_split hn1 hn2]; iexact Hpk
        isplitl [Hdk Hcp]
        · iexists K, some dir
          iframe Hdk Hcp
          ipureintro; exact hdko'
        isplitr
        · ipureintro
          exact walsAt_repl HAt hl1 rfl rfl (by simpa [cutClaim, hj1j] using hjjr)
        ihave Hnms := walNamesRes_insert _ _ _ _ dir lay1 (cutLay lay1 d.H.length g wr) hl1 rfl rfl $$ Hnms
        iframe Hnms; ipureintro; exact Hbd
      imodintro
      dsimp only [walCutQ, cutClaim]
      rw [hgbs']
      iframe Htn Hqn Hkey Hk Hpf Ho Hcf Hm2 Hb2
      rw [tailG_cut]
      iframe Hv
      iexists I
      iframe HI Hwc
      ipureintro; exact hI

end au

end WalFs
end EtcdGrove
end Perennial

end
