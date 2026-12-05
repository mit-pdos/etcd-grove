/-
`Commit`'s meta step (U10k of `notes/bbolt-proof-plan.md`): `tx.writeMeta()` over the writer's
working state `wtxW` and its database side `wdbLive` (`wLive`), with the commit point
`commitStep_commit`: the new tree's slots `S` (`slotsOwn`), the data's writer quarter and the
client's update go in; out comes either the published writer side at `C'` (the store's writer
state's publish flag set, a receipt more, the quarter at `Dn`, the update's `Q` of the new version and, B8, its synced mark `syncedB`), or, with an
error, everything as it was.
-/
module

public import Proof.go_etcd_io.bbolt.Commit.TailAcc
public import Proof.go_etcd_io.bbolt.Commit.Step
public import Proof.go_etcd_io.bbolt.Inv.BFileSynced

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section pure
variable [GooseExts]

/-- The writer side at the committed state `C`. -/
def WDb.withC (w : WDb) (C : CommitSt) : WDb := { w with C := C }

proj_simps WDb.withC


/-- The committed state the commit publishes: the meta `mv` (summed) over the new tree's pages. -/
abbrev pubC (C : CommitSt) (mv : Meta) (pages : Pages) : CommitSt :=
  C.publish (metaBuf mv) (metaSummed mv) pages

/-- The published state's txid is the meta's (the projection, without unfolding the checksum). -/
theorem WDb.withC_pubC_txid (w : WDb) (C : CommitSt) (mv : Meta) (pages : Pages) :
    (w.withC (pubC C mv pages)).C.txid = (metaSummed mv).txid'.toNat := rfl

/-- **`commitStep_commit`'s premises** for the committed state `C`, the writer's freelist `fl`,
the mapping `(b, l)`, the meta `mv` and the new tree's `pages` (the data `Dn`), the new slots `S`
holding `bs`. -/
def cpOK (C : CommitSt) (fl : FLPg) (b : Loc) (l : Nat) (mv : Meta) (pages : Pages) (Dn : Data)
    (S : List Nat) (bs : Nat → List w8) : Prop :=
  mv.txid'.toNat = C.txid + 1 ∧ metaValid (metaSummed mv) ∧
  (metaSummed mv).pageSize'.toNat = 4096 ∧ treeData (pubC C mv pages) = Dn ∧
  treeOK (pubC C mv pages) ∧ (pubC C mv pages).hwm ≤ 2 ^ 62 ∧
  (∀ s ∈ treeSlots C, s ∉ treeSlots (pubC C mv pages) → s ∈ pendSlots fl) ∧
  (∀ s, s ∈ S ↔ s ∈ treeSlots (pubC C mv pages) ∧ s ∉ slotsOf C fl) ∧
  (∀ id pg, (pubC C mv pages).pages !! id = some pg → C.pages !! id = some pg ∨
    ((∀ j < 1 + pageOverflow pg, id + j ∈ S) ∧
      pg = (List.range' id (1 + pageOverflow pg)).flatMap bs)) ∧
  flBelow fl (pubC C mv pages) (some (C.txid + 1)) ∧
  (∀ s ∈ treeSlots (pubC C mv pages), s ∉ pendSlots fl) ∧
  (∀ s ∈ S, (bs s).length = 4096 ∧ W64 (s : Int) ∉ fl.free ∧
    (∀ b' l', (some (b, l) : MapSt) = some (b', l') → s < l' / 4096) ∧ 2 ≤ s)

omit [GooseExts] in
theorem txDbQ_quarter : txDbQ 1 + (1 : Qp).half.half = 1 := by
  apply Subtype.ext
  simp only [txDbQ, QpMul, Qp.val_add]
  show (1 : Rat) * (1 / 2) + 1 * (1 / 2 / 2) + 1 / 2 / 2 = 1
  grind

omit [GooseExts] in
theorem txDbQ_quarter_op :
    DFrac.own (txDbQ 1) • DFrac.own (1 : Qp).half.half = DFrac.own (1 : Qp) := by
  show DFrac.own (txDbQ 1 + (1 : Qp).half.half) = _
  rw [txDbQ_quarter]

end pure

section res
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseSemantics] go_gctx hos sem in
/-- A receipt more, for the next txid. -/
theorem receipt_succ_sub (a t0 : Nat) :
    receipt (GF := GF) (a - t0) ∗ receipt 1 ⊢ receipt (a + 1 - t0) := by
  iintro H
  ihave H := (receipt_add (GF := GF) (a - t0) 1).2 $$ H
  have e : a - t0 + 1 = (a + 1 - t0) + (a - t0 + 1 - (a + 1 - t0)) := by omega
  rw [e]
  icases (receipt_add (GF := GF) _ _).1 $$ H with ⟨H, -⟩
  iexact H

/-- **`tx.writeMeta()`'s part of the working state**: the core, the registration, the statistics
token, `tx.db`, `tx.meta` (at `tx.db`'s fraction; its last quarter kept) and the meta copy; back
with any meta. -/
theorem cm_wmeta_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (X : WX) :
    wtxW (GF := GF) K tx r m X ⊢ K.core ∗ reg tx K.B r ∗ statsTok r m 1 ∗
      tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} K.db ∗
      tx.[Tx, go!"meta"] ↦{DFrac.own (txDbQ 1)} X.t.t.meta' ∗ X.t.t.meta' ↦ X.t.mv ∗
      ⌜X.t.t.meta' ≠ null⌝ ∗
      (∀ mv : Meta, statsTok r m 1 -∗ tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} K.db -∗
        tx.[Tx, go!"meta"] ↦{DFrac.own (txDbQ 1)} X.t.t.meta' -∗ X.t.t.meta' ↦ mv -∗
        wtxW K tx r m (X.withMv mv)) := by
  unfold wtxW wtxCore wtxHeap txFields
  iintro ⟨⟨#Hpkg, #Hcore, %Hc, #Hreg, ⟨%Hh, ⟨Hwr, Hmg, Hme, Hpg, Hch, Hwf, Hmv, Hpm, Hbufs⟩,
    Hrf, Hobjs, Hbobjs⟩, Hfills, Hbk, Hnl, Hdb, Hvo, Hst⟩, Hvc, Hmap⟩
  have hdb : r.db = K.db := Hc.1
  ihave Hdb : tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} K.db $$ [Hdb]
  · rw [← hdb]; iexact Hdb
  icases typedPointsto_not_null_dup _ _ _ $$ Hmv with ⟨Hmv, %Hmvn⟩
  ihave Hme : tx.[Tx, go!"meta"] ↦{DFrac.own (txDbQ 1) • DFrac.own (1 : Qp).half.half}
      X.t.t.meta' $$ [Hme]
  · rw [txDbQ_quarter_op]
    iexact Hme
  icases (dfractional (Φ := fun dq => typedPointsto (GF := GF) (tx.[Tx, go!"meta"]) X.t.t.meta' dq)
    _ _).1 $$ Hme with ⟨Hme, Hme4⟩
  iframe Hcore Hreg Hst Hdb Hme Hmv
  isplitr
  · ipureintro; exact Hmvn
  iintro %mv Hst Hdb Hme Hmv
  ihave Hme : tx.[Tx, go!"meta"] ↦{DFrac.own (txDbQ 1) • DFrac.own (1 : Qp).half.half}
      X.t.t.meta' $$ [Hme Hme4]
  · iapply (dfractional (Φ := fun dq => typedPointsto (GF := GF) (tx.[Tx, go!"meta"]) X.t.t.meta' dq)
      _ _).2
    iframe
  ihave Hdb : tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ 1)} r.db $$ [Hdb]
  · rw [hdb]; iexact Hdb
  rw [txDbQ_quarter_op]
  unfold WX.withMv
  iframe
  iframe #
  ipureintro; exact ⟨Hc, Hh⟩

end res

section step
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`Commit`'s meta step** (see the file header), for the writer side `w` mapped once at `b`
(`l` bytes), the store's writer state `wLive v w.C`, publishing `pubC w.C X.t.mv pages`. -/
theorem cm_meta_step (wp_writeMeta : Tx.writeMeta.spec (GF := GF) (hG := hG))
    (K : BC) (tx : Loc) (r : TxReg) (X : WX) (v : View) (w : WDb) (b : Loc) (l : Nat)
    (N' : Namespace) (S : List Nat) (bs : Nat → List w8) (pages : Pages) (Dn : Data)
    (Q : Nat → IProp GF) (A : IProp GF)
    {nc : Bool} (hA : A ⊢ ncAUd nc (commitAU K N' (treeData w.C) Dn) Q) (hN' : (↑(K.N .@ "crash") : CoPset) ⊆ ↑N')
    (Fb : GMap Nat (List w8)) (hms : w.ms = some (b, l)) (hmaps : w.m.maps = GMap.singleton b l)
    (hroot : uint.Z X.t.mv.root'.root' < uint.Z X.t.mv.pgid')
    (hflp : uint.Z X.t.mv.freelist' < uint.Z X.t.mv.pgid' ∨
      X.t.mv.freelist'.toNat = pgidNoFreelist)
    (haddr : 0 < X.t.t.meta'.addr) (hsz : 8192 ≤ w.m.size) (hl : 8192 ≤ l)
    (hcp : cpOK w.C w.fl b l X.t.mv pages Dn S bs)
    -- session S4: no synced freelist page published (`NoFreelistSync`), the old one freed, the new
    -- high-water mark's pages inside `maxMapSize` (`metaR`'s)
    (hC'fl : (pubC w.C X.t.mv pages).flpg = none) (hfreed : ∀ f, w.C.flpg = some f → f ∈ pendSlots w.fl)
    (hhwmb : (pubC w.C X.t.mv pages).hwm * 4096 ≤ 0xFFFFFFFFFFFF)
    -- W1, crash mode: the new tree inside the file (`DB.grow`), the crash size bounds agreeing
    -- (`Tx.write`'s sync)
    (hin : K.p.cs ≠ none → (pubC w.C X.t.mv pages).hwm * 4096 ≤ w.m.size ∧
      ∀ x ∈ S, 4096 * (x + 1) ≤ w.m.size)
    (hlh : K.p.cs ≠ none → w.m.lo = w.m.hi) :
    {{ wtxW (GF := GF) K tx r false X ∗ wdbLive K.B K.db K.p K.sp K.t0 tx (wLive v w.C) w ∗
        ghostVar K.B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
        slotsOwn (some (b, l) : MapSt) K.p S bs ∗ A ∗
        fbTok K.B w.C w.fl ((some v, some (w.C.txid + 1), false, true) : WSt) Fb }}
      (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"writeMeta")) (Val #()))
    {{ (err : GoInterface), RET #err; ∃ m' : OsMeta, ⌜m'.size = w.m.size ∧ m'.maps = w.m.maps⌝ ∗
        wtxW K tx r false (X.withMv (metaSummed X.t.mv)) ∗
        (⌜err = interface.nil⌝ ∨ ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err) ∗
        ((wdbLive K.B K.db K.p K.sp K.t0 tx ((some v, some (w.C.txid + 1), true, true) : WSt)
            ((w.reslot m' w.W w.wb).withC (pubC w.C X.t.mv pages)) ∗
          ghostVar K.B.st (1 : Qp).half.half (Dn, w.C.txid + 1) ∗ Q (w.C.txid + 1) ∗
          syncedB K.B (w.C.txid + 1)) ∨
         (⌜err ≠ interface.nil⌝ ∗
          wdbLive K.B K.db K.p K.sp K.t0 tx (wLive v w.C) (w.reslot m' w.W w.wb) ∗
          ghostVar K.B.st (1 : Qp).half.half (treeData w.C, w.C.txid) ∗
          slotsOwn (some (b, l) : MapSt) K.p S bs ∗ A ∗
          fbTok K.B w.C w.fl ((some v, some (w.C.txid + 1), false, true) : WSt) Fb)) }} := by
  wp_start_folded as ⟨Hw, Hd, Hstq, HS, Hau, Hfb⟩
  obtain ⟨htx, hval, hps, hDn, htree, hhwm, hdrop, hS, hbytes, hfl, hnp, hSb⟩ := hcp
  icases cm_wmeta_acc K tx r false X $$ Hw with ⟨#Hcore, #Hreg, Hst, Hdb, Hme, Hmv, %Hmvn, Hwb⟩
  unfold wdbLive wdbCoreG
  icases Hd with ⟨⟨Hcur, Hfl, Hmap, Hout, Hwv, Hfli, Hopn, Hwa, Hrw, Hfile, Hpath, Hdsz, Hmf, Hom,
    Hfo, Hfd, Hmc, Hmb, Hwc, Hwbs, Hjk⟩, Hflo, Hsp, Hrc⟩
  ihave Hres : cpRes K w.C w.fl b l v (w.C.txid + 1) false true (treeData w.C)
      $$ [Hout Hcur Hfl Hmap Hwv Hopn Hmc Hmb Hstq]
  · unfold cpRes; rw [← hms]; iframe
  ihave Hcp := commitStep_commit K N' w.C w.fl b l v true S bs Fb X.t.mv pages Dn Q A hA htx hval hps
    hDn htree hhwm hdrop hS hbytes hfl hnp hSb hC'fl hfreed hhwmb w.m hin hlh hN' $$ [Hres HS Hfb Hau]
  · iframe; iframe #
  icases dbPathLk_syncs _ _ _ $$ Hpath with ⟨Hpath, #Hsy⟩
  ihave #Hmd := BC.core_mode K $$ Hcore
  iapply wp_fupd
  wp_apply wp_writeMeta K tx r false 1 (DFrac.own (txDbQ 1)) X.t.t.meta' X.t.mv w.f w.fd w.C
    (pubC w.C X.t.mv pages) w.m b l
    (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) _ hroot hflp haddr hsz hmaps hl
    $$ [Hst Hdb Hme Hmv Hfile Hwa Hfo Hfd Hom Hsy Hcp]
    as %err ⟨Hst, Hdb, Hme, Hmv, Hfile, Hwa, Hfo, Hfd, %j, ⟨%om', Hom, %Hom'⟩, Hpost, %Hj, Herr⟩
  · iframe; iframe #
  have hX1 : flxS w.C w.fl w.wb = [] := by
    unfold flxS
    cases hf : w.C.flpg with
    | none => rfl
    | some f => simp only [hfreed f hf, ↓reduceIte]
  have hX2 : flxS (pubC w.C X.t.mv pages) w.fl w.wb = [] := by
    unfold flxS; rw [hC'fl]
  ihave Hw := Hwb $$ %(metaSummed X.t.mv) Hst Hdb Hme Hmv
  unfold cpPost
  icases Hpost with (⟨%hj, Hres, Hrc1, HQ⟩ | ⟨%hj, Hres, HS, Hfb, Hau⟩)
  · rw [if_pos hj]
    have hC'tx : (pubC w.C X.t.mv pages).txid = w.C.txid + 1 := by
      rw [show (pubC w.C X.t.mv pages).txid = (metaSummed X.t.mv).txid'.toNat from rfl,
        metaSummed_txid]; exact htx
    -- B8: the synced mark of the new version (the meta's second sync done, `bMeta` at `C'`)
    imod bMeta_syncedB K.B K.N K.db K.p (pubC w.C X.t.mv pages) [] om' $$ Hmd Hom with ⟨Hom, #Hsyn⟩
    ihave #Hsyn' : syncedB (GF := GF) K.B (w.C.txid + 1) $$ []
    · rw [← hC'tx]; iexact Hsyn
    imodintro
    iapply HΦ
    iexists om'
    isplitr
    · ipureintro; exact Hom'
    iframe Hw Herr
    ileft
    unfold cpRes
    icases Hres with ⟨Hout, Hcur, Hfl, Hmap, Hwv, Hopn, Hmc, Hmb, Hstq⟩
    ihave Hstq : ghostVar K.B.st (1 : Qp).half.half (Dn, w.C.txid + 1) $$ [Hstq]
    · rw [← hC'tx]; iexact Hstq
    iframe Hstq HQ Hsyn'
    ihave Hrc := receipt_succ_sub (GF := GF) w.C.txid K.t0 $$ [Hrc Hrc1]
    · iframe
    simp only [WDb.withC, WDb.reslot]
    rw [hC'tx, hms, Hom'.1]
    iframe
    rw [hX2, ← hX1]
    iexact Hwbs
  · imodintro
    iapply HΦ
    iexists om'
    isplitr
    · ipureintro; exact Hom'
    iframe Hw Herr
    iright
    isplitr
    · ipureintro
      intro he
      have := (Hj.2 he)
      omega
    rw [if_neg (by omega : j ≠ 4096)]
    unfold cpRes
    icases Hres with ⟨Hout, Hcur, Hfl, Hmap, Hwv, Hopn, Hmc, Hmb, Hstq⟩
    iframe Hstq HS Hau Hfb
    simp only [WDb.reslot]
    rw [hms, Hom'.1]
    iframe

end step

end bbolt
end EtcdGrove
end Perennial
