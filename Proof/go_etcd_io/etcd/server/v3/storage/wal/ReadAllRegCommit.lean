/- Lean-first (no Rocq counterpart).

# `ReadAll`'s registration proved, and folded with its commit (I3b, `wal-tc18`; W1 log, twenty-eighth
session)

* `walInvBody_readReg`: `walInvBody_readState`'s look with the pending registration inside
  (`walTailsRes_registerPend`): the idle tail's record boundary (`TailIdle.bound`, finding D), its last
  segment unmapped (`TailIdle.maps`, finding C) and exact give `TailMetaR`, its `|old|` the size
  (`walAbsD_old_exact`).
* `walInvRegisterPendLaw_holds`: the law `walInvRegisterPendLaw` (`ReadAllRegPend.lean`) proved.
* **`walInv_readCommitReg`**: `walInv_readCommit` (`ReadAllCommit.lean`) with the registration in the
  same invariant opening (the coordinator's decision, 2026-11-14): the update commits at the state the
  tail record holds (`walDurLe dc d`, `d` the record's), so `ReadAll` knows the record's history and
  metadata are the committed state's. `ReadAll` (`wal-readall26`) switches to it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllRegPend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCommit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailReg
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailLend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailCrashRep

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

theorem getLast?_of_drop {α : Type} {l : List α} {k : Nat} {a : α}
    (h : (l.drop k).getLast? = some a) : l.getLast? = some a := by
  rw [List.getLast?_drop] at h
  split at h
  · cases h
  · exact h

section pure
variable [GooseExts]

/-- **The registered tail's `OsMeta` facts** from an idle tail's (`TailIdle`'s `TailExact` and
`TailMaps`, `WalAbsD.metas`). -/
theorem TailIdle.tailMetaR {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    {g : SegG} (habs : WalAbsD C Mr d lay ents) (h : TailIdle C Mr d lay)
    (hg : lay.segs.getLast? = some g) : TailMetaR g.om g.bs ∧ lay.old.length = g.om.size := by
  have hm := habs.metas g (List.mem_of_getLast? hg)
  have hex := h.1 g hg
  have hlo : g.om.lo = g.om.size := by rw [hex.1, hm.1]
  have hhi : g.om.hi = g.om.size := by rw [hex.2, hm.1]
  exact ⟨⟨hm.1.symm, h.maps g hg, hlo, hhi⟩, walAbsD_old_exact habs hg hlo hhi⟩

end pure

section body
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- **The WAL as `ReadAll` reads it, its tail registered, not yet zeroed** (see the file header). -/
theorem walInvBody_readReg (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (dir : GoString) (i : Nat) (I : GMap GoString Nat) (hi : incOf I dir = i) (j : Ino)
    (X : List GoString) (hj0 : NamesH) (gs : List SegG) (gl : SegG)
    (hnm : ∀ g ∈ gs, hj0.cur !! g.name = some (.file g.ino))
    (hdrop : ∃ kk, (walNames hj0.cur).drop kk = gs.map (·.name))
    (hsz : ∀ g ∈ gs, g.om.size = g.bs.length) (hgl : gs.getLast? = some gl) (P : Prop) (hard : Bool) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walDirKey (W := W) dir i j X -∗ walIncQ (W := W) I -∗
      osNames (L := L) j (.except X) (DFrac.own (1 : Qp).half) hj0 -∗
      walTailsFrag (W := W) ∅ -∗
      ([∗list] g ∈ gs, osMeta (L := L) g.ino (DFrac.own (1 : Qp).half) g.om ∗
        osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) g.bs) -∗
      (⌜P⌝ ∨ walTornI (W := W) dir i) -∗
      (if hard then walDecStopI (W := W) dir i else (True : IProp GF)) ==∗
      ∃ (d : WalDur) (lay : WalLay) (kk : Nat) (γ : GName),
        ⌜s.wal !! dir = some d ∧ lay.j = j ∧ WalAbsD C Mr d lay hj0.cur ∧ TailExact lay ∧
          lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length ∧ lay.segs.drop kk = gs ∧
          TailMetaR gl.om gl.bs ∧ TailZ0 lay ∧ lay.old.length = gl.om.size ∧
          (∀ z, gl.om.zf = some z → gl.om.size ≤ z) ∧ (∀ y ∈ gl.bs, y = Fs.durB y.1) ∧
          CloseLeftOk X hj0 lay.segs gl⌝ ∗
        ⌜P ∨ (TailTorn C Mr d lay ∧ TornHandle C Mr d lay)⌝ ∗ ⌜hard = true → TailHard C Mr d lay ∧ HardHandle C Mr d lay⌝ ∗
        walInvBody (L := L) (W := W) C Mr R jr r s ∗ walDirKey (W := W) dir i j X ∗ walIncQ (W := W) I ∗
        osNames (L := L) j (.except X) (DFrac.own (1 : Qp).half) hj0 ∗
        walTailsFrag (W := W) (<[dir := γ]> (∅ : GMap GoString GName)) ∗
        walLentTokT (W := W) dir γ lay.old.length true lay.tgt ∗
        (letI := walAllG (W := W); ghostVar γ (1 : Qp).half (tailG d lay gl.ino none)) ∗
        ([∗list] g ∈ gs, osMeta (L := L) g.ino (DFrac.own (1 : Qp).half) g.om ∗
          osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) g.bs) := by
  iintro Hb Hk HI Hn Hf Hgs Hz Hhd
  subst hi
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl, Hcm, Hlays, %HW, %HWC, HCR, Htl, %Hab, %HNm, Hpk,
    ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  icases walDirKey_lookupI K dir j X I $$ Hdk Hk HI with %hK
  obtain ⟨lay, hj, hl, hlj, -, hXw, hOnce, -, hOther⟩ := Hdko.1 dir j X hK
  obtain ⟨d, hd⟩ : ∃ d, s.wal !! dir = some d := by
    cases h : s.wal !! dir with
    | none => rw [HW.2.1 dir h] at hl; cases hl
    | some d => exact ⟨d, rfl⟩
  obtain ⟨lay1, nm, hj', hl1, -, -, -, hWDC, habs, -⟩ := HW.1 dir d hd
  rw [hl] at hl1; cases hl1
  have hjj : hj' = hj := by
    obtain ⟨X', hX', hmem, -⟩ := hWDC
    by_cases hc : (lay.j, NameSet.except X', hj') = (j, NameSet.except X, hj)
    · simp only [Prod.mk.injEq] at hc; exact hc.2.2
    · exact absurd (exceptMem_dotWal hX') (hOther _ hmem hc hlj go!".wal" walNameP_dotWal)
  subst hjj
  obtain ⟨l1, l2, hcl, -, -⟩ := hOnce
  icases osClaims_agree (L := L) cl (j, NameSet.except X, hj') (by rw [hcl]; simp) hj0 $$ [Hcl Hn] with
    ⟨%h0, Hcl, Hn⟩
  · iframe Hcl Hn
  simp only at h0
  subst h0
  icases walTailsRes_idle C Mr s Ls F $$ Htl Hf with ⟨%hidle, Htl, Hf⟩
  icases walTailsRes_none C Mr s Ls F $$ Htl Hf with ⟨%hF, Htl, Hf⟩
  have hF' : F = ∅ := (GMap.lookup_empty_iff F).1 hF
  subst hF'
  have hid : TailIdle C Mr d lay := hidle dir d lay hd hl
  -- W1 Type bytes: the client's `P`, or `dir` torn in the invariant (`TornOk`)
  icases walTailsRes_tornOr C Mr s Ls ∅ dir I P $$ Htl Hz HI with ⟨%hPt, Htl, HI⟩
  have hPt' : P ∨ (TailTorn C Mr d lay ∧ TornHandle C Mr d lay) := by
    rcases hPt with h | ⟨d', lay', hd', hl', ht, hth⟩
    · exact Or.inl h
    · rw [hd] at hd'; cases hd'; rw [hl] at hl'; cases hl'; exact Or.inr ⟨ht, hth⟩
  -- F12 (D1): with `hard`, `dir` a hard stop in the invariant (`walTailsRes_hardIf`): its handle reads a hard stop
  icases walTailsRes_hardIf C Mr s Ls ∅ dir I hard $$ Htl Hhd HI with ⟨%hHd, Htl, HI⟩
  have hHd' : hard = true → TailHard C Mr d lay ∧ HardHandle C Mr d lay := by
    intro hh
    obtain ⟨d', lay', hd', hl', hT, -, hH⟩ := hHd hh
    rw [hd] at hd'; cases hd'; rw [hl] at hl'; cases hl'; exact ⟨hT, hH⟩
  have hsn : SegsNamed lay.segs hj0.cur := (HNm dir lay hl).1 hj0 hWDC
  have hnd : (lay.segs.map (·.ino)).Nodup := segsAll_nodup_segs HW.2.2.1 hl
  obtain ⟨kk, hkk⟩ := hdrop
  have hn : (lay.segs.drop kk).map (·.name) = gs.map (·.name) := by
    rw [List.map_drop, ← walNames_segs hsn habs.names.1 hnd habs.names.2]; exact hkk
  have hinos := segs_drop_inos hn hsn hnm
  icases (laysResF_del (L := L) ∅ Ls dir lay hl).1 $$ Hlays with ⟨Hsegs, Hrest⟩
  icases (segResF_empty_list (L := L) lay.segs).1 $$ Hsegs with Hsegs
  icases (rs_bigSepL_take_drop (segRes (L := L)) lay.segs kk).1 $$ Hsegs with ⟨Hpre, Hsuf⟩
  icases halves_agree (L := L) gs (lay.segs.drop kk) hinos hsz
    (fun g hg => (habs.metas g (List.mem_of_mem_drop hg)).1) $$ Hgs Hsuf with ⟨%hom, Hgs, Hsuf⟩
  have hdeq := segs_drop_eq hn hsn hnm hom
  have hglL : lay.segs.getLast? = some gl := getLast?_of_drop (by rw [hdeq]; exact hgl)
  obtain ⟨htm, hold⟩ := hid.tailMetaR habs hglL
  -- the registration, not yet zeroed
  imod walTailsRes_registerPend (W := W) C Mr s Ls ∅ dir d lay gl ⟨hd, hl, hglL, hid.bound habs⟩
    (fun h => h.elim Or.inl (fun hwz => Or.inr (habs.repOld hid.1 hwz))) $$ Htl Hf with ⟨%γ, %hz0, Htl, Hf, Hpt, Hv⟩
  isimp only [GMap.lookup_empty] at Hv
  imodintro
  iexists d, lay, kk, γ
  isplitr
  · ipureintro
    have hsyn := hid.synced gl hglL
    have hsz := (habs.metas gl (List.mem_of_getLast? hglL)).1
    refine ⟨hd, hlj, habs, hid.1, hid.2.1, hdeq, htm, hz0, hold,
      fun z hz => by rw [hsz]; exact hsyn.2 z hz, hsyn.1, hXw, hsn, habs.names.1, hnd, habs.names.2,
      fun g hg => ?_, hglL⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hg
    obtain ⟨sq, ix, hnm, -⟩ := habs.nameBound k g hk
    exact ⟨sq, ix, hnm⟩
  isplitr
  · ipureintro; exact hPt'
  isplitr
  · ipureintro; exact hHd'
  iframe Hk HI Hn Hf Hgs Hpt Hv
  iexists Ls, cl, n, ∅
  iframe Hg Hcm HCR Htl Hpk Hnms Hcl
  isplitr
  · ipureintro; exact Har
  isplitl [Hpre Hsuf Hrest]
  · iapply (laysResF_del (L := L) ∅ Ls dir lay hl).2
    iframe Hrest
    iapply (segResF_empty_list (L := L) lay.segs).2
    iapply (rs_bigSepL_take_drop (segRes (L := L)) lay.segs kk).2
    iframe
  isplitr
  · ipureintro; exact HW
  isplitr
  · ipureintro; exact HWC
  isplitr
  · ipureintro; exact Hab
  isplitr
  · ipureintro; exact HNm
  isplitl [Hdk Hcp]
  · iexists K, cp; iframe Hdk Hcp; ipureintro; exact Hdko
  isplitr
  · ipureintro; exact HAt
  ipureintro; exact Hbd

end body

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- **`walInvRegisterPendLaw` proved** (see the file header). -/
theorem walInvRegisterPendLaw_holds (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (r : GoString) : walInvRegisterPendLaw (hG := hG) (W := W) C Mr R jr r := by
  intro dir i I j X hj0 gs gl hi hnm hdrop hsz hgl
  iintro #Hinv Hnc Hk HI Hn Htf Hh
  imod walInv_open (L := hG.goose_localGS) C Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc
    with ⟨⟨%s, Hb⟩, Hnc, Hcl⟩
  imod walInvBody_readReg (L := hG.goose_localGS) C Mr R jr r s dir i I hi j X hj0 gs gl hnm hdrop hsz hgl True false
    $$ Hb Hk HI Hn Htf Hh [] [] with ⟨%d, %lay, %kk, %γ, %hrs, -, -, Hb, -, HI, Hn, Htf, Hpt, Hv, Hh⟩
  · ileft; ipureintro; trivial
  · isimp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
  imod Hcl $$ [Hb] with -
  · iexists s; iexact Hb
  imodintro
  iframe Hnc HI Hn Hh
  iexists d, lay, kk, γ
  iframe Htf Hpt Hv
  ipureintro
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hrs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **`ReadAll`'s update committed and its tail registered at one look** (see the file header):
`walInv_readCommit`'s post with the pending registration's (`walInvRegisterPendLaw`'s). The update
raises `unl` to `pf` of the client's state `dc` (`ReadAll`: `walOpenPos` at its base; as `Open`'s,
`walInvBody_unl`: no part of the invariant reads `unl`), so the read segments' range, below `pf dc`
(`hPre`), is registered below `unl`; the raised client state `dc` lies below the registered record's
`d` (`walDurLe`: the same history, cut and metadata). (Until 2026-12-06 the client's premise gave
`segStart … ≤ d.unl`: ledger, "`ReadAll` raises `unl`".) -/
theorem walInv_readCommitReg {Lo : List (GoString × Qp)} (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (w : Loc) (dir : GoString) (sn : w64 × w64) (j : Ino) (X : List GoString) (hj0 : NamesH)
    (gs : List SegG) (gl : SegG)
    (hnm : ∀ g ∈ gs, hj0.cur !! g.name = some (.file g.ino))
    (hdrop : ∃ kk, (walNames hj0.cur).drop kk = gs.map (·.name))
    (hsz : ∀ g ∈ gs, g.om.size = g.bs.length) (hgl : gs.getLast? = some gl)
    (Pre Pre2 : WalDur → Prop) (pf : WalDur → Nat) (Q : WalDur → IProp GF) (ic : Nat) (Pt : Prop) (hard : Bool)
    (hPre : ∀ dc d lay kk, Pre dc → walDurLe { dc with unl := max dc.unl (pf dc) } d →
      WalAbsD C Mr d lay hj0.cur → lay.segs.drop kk = gs → segStart lay.cuts (lay.first + kk) ≤ pf dc) :
    ⊢ walInv (L := hG.goose_localGS) (W := W) C Mr R jr r -∗ osSharedInv (L := hG.goose_localGS) R -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ walDirKey (W := W) dir ic j X -∗
      osNames (L := hG.goose_localGS) j (.except X) (DFrac.own (1 : Qp).half) hj0 -∗
      walTailsFrag (W := W) ∅ -∗ walNamesFragS (W := W) ⟨none, none, Lo⟩ -∗
      ([∗list] g ∈ gs, osMeta (L := hG.goose_localGS) g.ino (DFrac.own (1 : Qp).half) g.om ∗
        osBytes (L := hG.goose_localGS) g.ino 0 (DFrac.own (1 : Qp).half) g.bs) -∗
      walOpening (W := W) w dir sn ic -∗ (⌜Pt⌝ ∨ walTornI (W := W) dir ic) -∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ d : WalDur, walDiskAtI (W := W) dir ic d ∗ ⌜Pre d⌝ ∗ (⌜Pre2 d⌝ ∨ walTornI (W := W) dir ic) }>
        @ walAuMask, ∅
        <{ walDiskAtI (W := W) dir ic { d with unl := max d.unl (pf d) },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q d }>) -∗
      (if hard then walDecStopI (W := W) dir ic else (True : IProp GF)) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      osNames (L := hG.goose_localGS) j (.except X) (DFrac.own (1 : Qp).half) hj0 ∗
      ([∗list] g ∈ gs, osMeta (L := hG.goose_localGS) g.ino (DFrac.own (1 : Qp).half) g.om ∗
        osBytes (L := hG.goose_localGS) g.ino 0 (DFrac.own (1 : Qp).half) g.bs) ∗
      walOpening (W := W) w dir sn ic ∗
      ∃ (dc d : WalDur) (lay : WalLay) (kk : Nat) (γ : GName) (s : AbsDiskState) (nm : GoString)
        (q : Qp) (hn : NamesH),
        Q dc ∗ walPast (W := W) s ∗ (∃ I0, walPastI (W := W) (s, I0) ∗ ⌜incOf I0 dir = ic⌝) ∗
        walLenLb (W := W) w dir ic dc.H.length ∗
        osNames (L := hG.goose_localGS) jr (.only [nm]) (DFrac.own q) hn ∗
        walNamesFragS (W := W) ⟨none, none, (nm, q) :: Lo⟩ ∗
        osLogLb (L := hG.goose_localGS) hn.next ∗
        walTailsFrag (W := W) (<[dir := γ]> (∅ : GMap GoString GName))
          (<[dir := segStart lay.cuts (lay.first + kk)]> (∅ : GMap GoString Nat)) ∗
        walPendTok (W := W) dir γ lay.old.length ∗
        (letI := walAllG (W := W); ghostVar γ (1 : Qp).half (tailG d lay gl.ino none)) ∗
        ⌜Pre dc ∧ walDurLe { dc with unl := max dc.unl (pf dc) } d ∧ s.wal !! dir = some d ∧ lay.j = j ∧ WalAbsD C Mr d lay hj0.cur ∧
          TailExact lay ∧ lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
          lay.segs.drop kk = gs ∧ TailMetaR gl.om gl.bs ∧ TailZ0 lay ∧ lay.old.length = gl.om.size ∧
          InArea r dir nm ∧ NameOk nm ∧ hn.cur !! nm = some (.dir j) ∧
          ClaimCoh hn jr (.only [nm]) ∧
          (∀ z, gl.om.zf = some z → gl.om.size ≤ z) ∧ (∀ y ∈ gl.bs, y = Fs.durB y.1) ∧
          CloseLeftOk X hj0 lay.segs gl ∧ ((Pre2 dc ∧ Pt) ∨ (TailTorn C Mr d lay ∧ TornHandle C Mr d lay)) ∧
          (hard = true → TailHard C Mr d lay ∧ HardHandle C Mr d lay)⌝ := by
  iintro #Hinv #Hsi Hnc #Hk Hn Htf Hnf Hh Ho #Htor Hau Hhd
  imod walInv_open (L := hG.goose_localGS) C Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc
    with ⟨⟨%s, Hb⟩, Hnc, Hcl⟩
  -- the client's update (committed unchanged below); W1 Type bytes: its `Pre2`, or the incarnation torn
  ihave Hau := Hau $$ Hnc
  ihave Hau := atomic_update_mask_weaken walAuMask_sub_top' $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%dc, ⟨Hdc, %hpre, #Hz⟩, Hucl⟩
  -- the update's raise of `unl` (`walInvBody_unl`, as `Open`'s): the client's state follows it
  unfold walDiskAtI
  unfold walDirIsI
  icases Hdc with ⟨%M0, %I00, HM0, HI0, %HMd0, %hic0⟩
  imod walInvBody_unl C Mr R jr r s dir (pf dc) M0 $$ Hb HM0 with ⟨%hMs0, Hb, HM0, -⟩
  obtain ⟨ds, hsd, hles⟩ : ∃ ds, s.wal !! dir = some ds ∧ walDurLe dc ds := by
    obtain ⟨d00, hM00, hle00⟩ := (walOptLe_some_iff _ _).1 HMd0
    have h1 := hMs0 dir
    rw [hM00] at h1
    obtain ⟨ds, hds, hle1⟩ := (walOptLe_some_iff _ _).1 h1
    exact ⟨ds, hds, walDurLe_trans hle00 hle1⟩
  have hsd' := unlSt_lookup_self s dir (pf dc) ds hsd
  ihave Hdc : walDirIsI (W := W) dir ic (some { dc with unl := max dc.unl (pf dc) }) $$ [HM0 HI0]
  · iunfold walDirIsI
    iexists (unlSt s dir (pf dc)).wal, I00
    iframe HM0 HI0
    ipureintro
    exact ⟨(walOptLe_some_iff _ _).2 ⟨_, hsd', walDurLe_unl _ hles⟩, hic0⟩
  clear hsd'
  generalize unlSt s dir (pf dc) = s
  icases walOpening_incQ (W := W) w dir sn ic $$ Ho with ⟨%IQ, HIQ, %hIQ, Ho⟩
  -- R1: the client's `Pt`, or the incarnation torn (with the update's own disjunct)
  ihave #Hz2 : (⌜Pre2 dc ∧ Pt⌝ ∨ walTornI (W := W) dir ic) $$ []
  · icases Htor with (%hpt | #Ht2)
    · icases Hz with (%hz | #Ht)
      · ileft; ipureintro; exact ⟨hz, hpt⟩
      · iright; iexact Ht
    · iright; iexact Ht2
  imod walInvBody_readReg (L := hG.goose_localGS) C Mr R jr r s dir ic IQ hIQ j X hj0 gs gl hnm hdrop hsz hgl
    (Pre2 dc ∧ Pt) hard $$ Hb Hk HIQ Hn Htf Hh Hz2 Hhd with ⟨%d, %lay, %kk, %γ, %hrs, %hz2, %hHd, Hb, -, HIQ, Hn, Htf, Hpt, Hv, Hh⟩
  imod walInvBody_past C Mr R jr r s $$ Hb with ⟨Hb, #Hp⟩
  imod walInvBody_nameClaim C Mr R jr r s dir ic IQ hIQ j X Lo $$ Hb Hnf Hk HIQ
    with ⟨Hb, HIQ, %nm, %q, %hn, Hnf, Hnn, %hnc⟩
  ihave Ho := Ho $$ HIQ
  imod walInvBody_pastAt C Mr R jr r s dir ic (some { dc with unl := max dc.unl (pf dc) }) $$ Hb Hdc with ⟨Hb, Hdc, %I0, %hI0, #HpI⟩
  unfold walDirIsI
  icases Hdc with ⟨%M, %I, HM, HI, %HMd, %hic⟩
  icases walInvBody_mapLe (L := hG.goose_localGS) C Mr R jr r s M $$ Hb HM with ⟨%HMs, Hb, HM⟩
  obtain ⟨d0, hM0, hle0⟩ := (walOptLe_some_iff _ _).1 HMd
  have hle : walDurLe { dc with unl := max dc.unl (pf dc) } d := by
    have h1 := HMs dir
    rw [hM0, hrs.1] at h1
    obtain ⟨ds, hds, hle1⟩ := (walOptLe_some_iff _ _).1 h1
    cases hds
    exact walDurLe_trans hle0 hle1
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ [HM HI] with ⟨Hnc, HQ⟩
  · iexists M, I; iframe HM HI; ipureintro; exact ⟨HMd, hic⟩
  -- the read segments' range registered (unit `locks`, session 5)
  have hbu : segStart lay.cuts (lay.first + kk) ≤ d.unl := by
    have hu : max dc.unl (pf dc) = d.unl := hle.2.1
    rw [← hu]
    exact Nat.le_trans (hPre dc d lay kk hpre hle hrs.2.2.1 hrs.2.2.2.2.2.1) (Nat.le_max_right _ _)
  imod walInvBody_lksSet (L := hG.goose_localGS) C Mr R jr r s _ ∅ _ (LksOk.single hrs.1 hbu)
    $$ Hb Htf with ⟨Hb, Htf⟩
  imod Hcl $$ [Hb] with -
  · iexists s; iexact Hb
  ihave ⟨Ho, #Hlen⟩ := walOpening_lenLb (W := W) w dir sn ic s I0 d dc.H.length hrs.1
    (by have hH : dc.H = d.H := hle.1
        rw [hH]; exact Nat.le_refl _) $$ Ho HpI
  rw [hI0]
  imod osNames_next (L := hG.goose_localGS) R jr _ _ hn CoPset.subseteq_top $$ Hsi Hnn
    with ⟨Hnn, #Hlb⟩
  imod osNames_coh (L := hG.goose_localGS) R jr _ _ hn CoPset.subseteq_top $$ Hsi Hnn
    with ⟨Hnn, %hcoh⟩
  imodintro
  iframe Hnc Hn Hh Ho
  iexists dc, d, lay, kk, γ, s, nm, q, hn
  ihave Hpt := walLentTokT_forget (W := W) _ _ _ _ _ $$ Hpt
  iframe HQ Hp Hlen Hnn Hnf Hlb Htf Hpt Hv
  isplitr
  · iexists I0; iframe HpI; ipureintro; exact hI0
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hrs
  exact ⟨hpre, hle, h1, h2, h3, h4, h5, h6, h7, h8, h9, hnc.1, hnc.2.1, hnc.2.2, hcoh, h10, h11, h12, hz2, hHd⟩

end iris

end WalFs
end EtcdGrove
end Perennial

end
