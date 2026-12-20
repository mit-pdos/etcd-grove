/-
`tx.writeMeta()` (U10 of `notes/bbolt-proof-plan.md`; design §3.11, Commit step 7): the meta page
built in a fresh buffer (`metaBuf`), written at slot `txid % 2` and then synced unless `NoSync`,
both under `metalock` (the fork's 9084601: no reader begins between the two,
`issues/bbolt-reader-sees-unsynced-commit.md`). The commit point is the caller's: right after the `WriteAt`, still under
`metalock`, its view shift `Hcp` gets `metalock`'s resource, hands over the slot's page-cache
bytes and the client halves of its mapped cells, and gets them back as the write left them, which
for one aligned OS page is all of `metaBuf mv` or nothing (`j = 4096` or `j = 0`), whatever
`WriteAt` returned: `WriteAt.spec`'s page cut (`PwCut`, `notes/bbolt-port-plan.md` §2.4); all of it
when the file system does not fail (`FsNoErr`: the write ends below `maxBytes`), which lets
`Commit` fire its update in the step's first half, before the `pwrite` (`Commit/Step.lean`).

The spec is over local resources (the writer side's fields and file, which `Commit` takes from
`wdbLive`): `db.ops.writeAt` holds `db.file.WriteAt`'s method value, which `wdbCoreG` does not
yet say (its `wa` is unconstrained: reported, U10).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Commit.MetaBuf
public import Proof.go_etcd_io.bbolt.Mmap.Logger
public import Proof.go_etcd_io.bbolt.Mmap.Cells
public import Proof.go_etcd_io.bbolt.Mmap.RemapCells
public import Proof.go_etcd_io.bbolt.Commit.MetaPage
public import Proof.go_etcd_io.bbolt.Commit.PwMeta
public import Spec.go_etcd_io.bbolt.DB__pageInBuffer
public import Spec.go_etcd_io.bbolt.fdatasync
public import Proof.go_etcd_io.bbolt.Inv.SyncUses
public import Spec.os.CrashStIL
public import Proof.go_etcd_io.bbolt.Inv.BFileCommit
public import Proof.go_etcd_io.bbolt.Inv.BFileSynced
public import Spec.go_etcd_io.bbolt.TxStats__IncWrite
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Write
public import Spec.go_etcd_io.bbolt.internal.common.Page__Id
public import Spec.os.File__WriteAt
public import Perennial.Proof.sync.Results
public import Perennial.Proof.sync.Link
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.bbolt.Mmap.Infra

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- The commit step `writeMeta` runs under `metalock` around the meta page's `WriteAt` (slot `s`,
the mapping's base `b`), committing `C` to `C'` (the writer's share of the file's `OsMeta` at
`om`). In three parts:
* from `metalock`'s resource, the persistent receipt `⧖ m` of the committed txid;
* given it raised to `⧖ (m + 1)` by the next step (session bbolt-inv: `metaR`'s receipt of the
  committed txid) and the writer's share `bMeta`, **the commit point**, before the `pwrite` starts
  (the caller's update fires under `FsNoErr`; W1: in crash mode the file's value moves to
  committing, `bMetaCm`): the slot's page-cache bytes (whole), its cells' client halves (as bytes
  at ½), and, in crash mode, that the slot and the meta are `C'`'s current ones;
* given back the cells as the write left them (`j` bytes written, all or nothing; all when the
  file system does not fail, `FsNoErr`) and a time receipt (of a step under `metalock`, for the
  writer side's receipts), `metalock`'s resource and, for the slot's bytes as the write left them
  (as the sync leaves them: the same values), `Ψ j`. The resource comes back with its synced mark
  weakened to `syncedB ν ∨ ⌜ν = C'.txid⌝` (B9: `C'` is not synced yet); `writeMeta` restores it after
  the meta's `fdatasync`, before it unlocks (`metaR_synced`). -/
def commitStep (K : BC) (s : Nat) (b : Loc) (buf : List w8) (C C' : CommitSt) (om : OsMeta)
    (Ψ : Nat → IProp GF) : IProp GF :=
  iprop(metaR K.B K.db K.p ={⊤}=∗ ∃ m : Nat, ⧖ m ∗
    (⧖ (m + 1) -∗ bMeta K.p C [] om -∗ |NC={⊤}=> ∃ (xs : List ByteG) (old : List w8),
      bBytes K.p (4096 * s) (DFrac.own 1) xs ∗
      ⌜xs.length = 4096 ∧ old.length = 4096 ∧
        (K.p.cs ≠ none → C'.txid % 2 = s ∧ C'.slot C'.txid = buf)⌝ ∗
      bytesPointsto (b +ₗ ((4096 * s : Nat) : Int)) (DFrac.own (1 : Qp).half) old ∗
      bMetaCm K.p C' C [] om ∗
      ∀ (j : Nat) (ys : List ByteG),
        ⌜(j = 0 ∨ j = 4096) ∧ (FsNoErr → j = 4096) ∧
          ys.map Prod.fst = (if j = 0 then xs.map Prod.fst else buf)⌝ -∗
        bytesPointsto (b +ₗ ((4096 * s : Nat) : Int)) (DFrac.own (1 : Qp).half) (ys.map Prod.fst) -∗
        receipt 1 -∗ |NC={⊤}=> metaR K.B K.db K.p (fun ν => iprop(syncedB K.B ν ∨ ⌜ν = C'.txid⌝)) ∗
          ∀ ys' : List ByteG, ⌜ys'.map Prod.fst = ys.map Prod.fst⌝ -∗
            bBytes K.p (4096 * s) (DFrac.own 1) ys' -∗ Ψ j))

/-- **`tx.writeMeta()`** (see the file header): the meta `mv` (as `Meta.Write` needs it) written
at slot `mv.txid % 2` of a file of at least two pages mapped once at `b` (at least two pages);
the commit step `commitStep` runs under `metalock`. Afterwards the meta is summed, the file's
size and mappings are unchanged, and `Ψ j` holds for the bytes written `j` (all of them on
success); the writer's share of the file's `OsMeta` (`bMeta`) is at the committed state `C` before,
and at `C'` once the meta is written (`j = 4096`; W1: in crash mode the commit step's commit point
says the slot and the meta are `C'`'s, the write and the second sync go through the crash
invariant, `bMetaCm`, and the file's sync options are on, `bSyncs`). -/
abbrev Tx.writeMeta.spec : Prop :=
  ∀ (K : BC) (tx : Loc) (r : TxReg) (sm : Bool) (q : Qp) (dq : DFrac) (mp : Loc) (mv : Meta)
    (f : Loc) (fd : w64) (C C' : CommitSt) (om : OsMeta) (b : Loc) (l : Nat) (dqf dqw : DFrac)
    (Ψ : Nat → IProp GF),
  uint.Z mv.root'.root' < uint.Z mv.pgid' →
  (uint.Z mv.freelist' < uint.Z mv.pgid' ∨ mv.freelist'.toNat = pgidNoFreelist) →
  0 < mp.addr → 8192 ≤ om.size → om.maps = GMap.singleton b l → 8192 ≤ l →
  {{ K.core (GF := GF) ∗ reg tx K.B r ∗ statsTok r sm q ∗
      tx.[Tx, go!"db"] ↦{dq} K.db ∗ tx.[Tx, go!"meta"] ↦{dq} mp ∗ mp ↦ mv ∗
      K.db.[DB, go!"file"] ↦{dqf} f ∗
      (K.db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd K.p.path dqf ∗ osFd fd dqf (dbFd K.p.ino) ∗
      bMeta K.p C [] om ∗ bSyncs K.db K.p ∗
      commitStep K (mv.txid'.toNat % 2) b (metaBuf mv) C C' om Ψ }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"writeMeta")) (Val #()))
  {{ (err : GoInterface), RET #err; statsTok r sm q ∗
      tx.[Tx, go!"db"] ↦{dq} K.db ∗ tx.[Tx, go!"meta"] ↦{dq} mp ∗ mp ↦ metaSummed mv ∗
      K.db.[DB, go!"file"] ↦{dqf} f ∗
      (K.db.[DB, go!"ops"]).[dbOps, go!"writeAt"] ↦{dqw}
        methods (go.GoType.PointerType os.File.ty) go!"WriteAt" #f ∗
      fileOwn f fd K.p.path dqf ∗ osFd fd dqf (dbFd K.p.ino) ∗
      ∃ j : Nat, (∃ om' : OsMeta, bMeta K.p (if j = 4096 then C' else C) [] om' ∗
        ⌜om'.size = om.size ∧ om'.maps = om.maps⌝) ∗
      Ψ j ∗ ⌜(j = 0 ∨ j = 4096) ∧ (err = interface.nil → j = 4096)⌝ ∗
        (⌜err = interface.nil⌝ ∨ ⌜err ≠ interface.nil⌝ ∗ storageErr err) }}

end spec

set_option hygiene false in
/-- `wp_take_receipt as Hr` and `wp_raise_receipt H` (`Proof/ReceiptTactics.lean`) in one step
(session bbolt-inv, the meta write): the next resolution's step gives its exclusive receipt `Hr`
and raises `H : ⧖ m` (in the intuitionistic context) to `⧖ (m + 1)`, still named `H`. -/
macro "wp_take_receipt" " as " Hr:ident " raising " H:ident : tactic => `(tactic| (
  wp_to_resolve
  first
    | wp_bind (App (Val (GoInstruction (FuncResolve _ _))) (Val _))
    | wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
  iapply wp_go_step_preceipt'
  case hv => exact isPanic_intoVal _
  isplitr
  · iexact $H:ident
  iclear $H:ident
  inext
  iintro $Hr:ident #$H:ident -
  iapply wp_value'))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

omit hos sem package_sem in
/-- The client halves of a slot's cells, as `WriteAt`'s `mcellsAny` over the one mapping. -/
theorem wm_cells_of_bytes (b : Loc) (l lo : Nat) (old : List w8) (hl : lo + 4096 ≤ l)
    (hlen : old.length = 4096) :
    bytesPointsto (GF := GF) (b +ₗ ((lo : Nat) : Int)) (DFrac.own (1 : Qp).half) old ⊢
      mcellsAny (GF := GF) {[b := l]} lo (lo + 4096) := by
  unfold mcellsAny
  refine Entails.trans ?_ BigSepM.bigSepM_singleton.2
  rw [show min lo l = lo by omega, show min (lo + 4096) l - lo = old.length by omega]
  exact (bytes_cellsR b old lo).trans (exists_intro (Ψ := fun vf => cellsR b lo old.length vf) _)

omit [GooseSemantics] go_gctx hos sem package_sem in
theorem wm_cells_any (b : Loc) (l lo : Nat) (hl : lo + 4096 ≤ l) :
    mcellsAny (GF := GF) {[b := l]} lo (lo + 4096) ⊢ ∃ vf, cellsR (GF := GF) b lo 4096 vf := by
  unfold mcellsAny
  refine BigSepM.bigSepM_singleton.1.trans ?_
  rw [show min lo l = lo by omega, show min (lo + 4096) l - lo = 4096 by omega]

omit [GooseSemantics] hos in
/-- A `Pgid` is formatted as its integer (a named `uint64` without methods). -/
theorem pgid_argWf (v : w64) : _root_.Perennial.fmt.ArgWf (interface.mk Pgid.ty #v) := by
  have hu : underlying Pgid.ty = go.uint64 := go.IsUnderlying.is_underlying
  have hni : ¬ _root_.Perennial.fmt.IsIntType Pgid.ty := by
    simp [_root_.Perennial.fmt.IsIntType, Pgid.ty, go.int, go.int64, go.int32, go.int16, go.int8,
      go.uint, go.uint64, go.uint32, go.uint16, go.uint8]
  have hint : _root_.Perennial.fmt.IsIntType (underlying Pgid.ty) := by
    rw [hu]; simp [_root_.Perennial.fmt.IsIntType]
  have hnf := _root_.Perennial.fmt.NoFmtMethods.of_methodSetIs_nil Pgid.ty
  refine ⟨fun h => ?_, fun _ => ⟨uint.Z v, .named _ _ _ hni hint hnf ?_⟩, Or.inr (Or.inl (Or.inr ⟨hint, hnf⟩))⟩
  · simp [Pgid.ty, go.string] at h
  · show _root_.Perennial.fmt.IntArgValue (interface.mk (underlying Pgid.ty) #v) (uint.Z v)
    rw [hu]; exact .uint64 v

set_option maxRecDepth 20000 in
theorem Tx.writeMeta.wp_proof (hLogger : DB.Logger.spec (GF := GF) (hG := hG))
    (hPIB : DB.pageInBuffer.spec (GF := GF) (hG := hG))
    (hWrite : internal.common.Meta.Write.spec (GF := GF) (hG := hG))
    (hId : internal.common.Page.Id.spec (GF := GF) (hG := hG))
    (hWriteAt : os.File.WriteAt.specStorage (GF := GF) (hG := hG))
    (hSync : fdatasync.spec (GF := GF) (hG := hG))
    (hInc : TxStats.IncWrite.spec (GF := GF) (hG := hG))
    (hWC : os.File.WriteAt.specCrashILR (GF := GF) (hG := hG)) :
    Tx.writeMeta.spec (GF := GF) (hG := hG) := by
  intro K tx r sm q dq mp mv f fd C C' om b l dqf dqw Ψ hroot hfl hmp hsz hmaps hl
  wp_start as ⟨#Hcore, #Hreg, Hst, Hdb, Hme, Hmv, Hf, Hwa, Hfo, Hfd, Hm, #Hsy, Hcp⟩
  ihave #Hcore' : isBoltCoreP K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.core; iexact Hcore
  unfold isBoltCoreP
  icases Hcore' with ⟨#Hdbl, #Ht0, %Ht0, #Hpkg, #Hos, #Hfix, ⟨%γHml, #Hml⟩, #Hmm, #Hsl, #Hpi, #Hti, -⟩
  icases BC.core_bfile K $$ Hcore with ⟨#Hci, %hns⟩
  iunfold dbFixed at Hfix
  icases Hfix with ⟨#Hps, #Hsp, ⟨%lg, #Hlg, #Hlgok⟩, -, -, -, ⟨%ns, #Hns⟩, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hpkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  wp_auto
  iunfold dbLogger at Hlgok
  wp_apply hLogger K.db lg Ht0.2.1 $$ []
  · iframe #
  wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hbuf, -⟩
  · ipureintro; decide
  rw [show (zero_val w8 : w8) = W8 0 from rfl]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbuf
  ihave %Hpos := ownSlice_ptr_pos _ _ _ (List.ne_nil_of_length_pos (by rw [List.length_replicate]; decide)) $$ Hbuf
  icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hpos $$ Hbuf
    with ⟨Hb, Hback⟩
  rw [flatMap_encode_w8]
  have hslen : sl.len.toNat = 4096 := by
    have h1 := Hlen.1; have h2 := Hlen.2
    rw [List.length_replicate] at h1; simp only [sint.nat] at h1
    word
  wp_apply hPIB K.db sl (W64 0) (by simp [hslen]) (by simp [hslen]) Hpos $$ []
  · iframe #
  rw [show (((0 * 4096 : Nat)) : Int) = 0 from rfl, loc_add_0]
  icases zeroPage_meta sl.ptr Hpos $$ Hb with ⟨%Hmax, Hh, Hm0, Hz⟩
  wp_apply hWrite mp sl.ptr mv zeroHdr _ hroot hfl hmp Hpos (by omega) $$ [Hmv Hh Hm0] as ⟨Hmv, Hh, Hm0⟩
  · iframe #; iframe
  wp_apply +noauto sync.Mutex.wp_Lock $$ [$Hsync $Hml] as ⟨Hlk, HR⟩
  -- the commit step's first half (its persistent receipt `Hm'`, raised by the next step)
  iunfold commitStep at Hcp
  imod Hcp $$ HR with ⟨%m, #Hm', Hk1⟩
  wp_take_receipt as Hrc raising Hm'
  -- the commit point (the update fires under `FsNoErr`; in crash mode the file's value moves)
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod Hk1 $$ Hm' Hm Hnc with ⟨Hnc, %xs, %old, Hxs, %Hxl, Hold, Hm, Hk⟩
  imodintro
  iframe Hnc
  wp_apply hId $$ [Hh] as Hh
  · iframe #; iframe
  have hoff : ((mv.txid' % W64 2) * W64 4096).toNat = 4096 * (mv.txid'.toNat % 2) := by
    have h2 : (mv.txid' % W64 2).toNat = mv.txid'.toNat % 2 := by simp
    rw [BitVec.toNat_mul, h2]; simp; omega
  have hs2 : mv.txid'.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
  -- the buffer's bytes, as `WriteAt` takes them
  icases metaPage_bytes sl.ptr mv Hpos $$ [Hh Hm0 Hz] with Hb
  · iframe
  ihave Hsl := Hback $$ %(metaBuf mv) %(by rw [metaBuf_length, List.length_replicate]) [Hb]
  · rw [flatMap_encode_w8]; iexact Hb
  ihave Hc : mcellsAny om.maps ((mv.txid' % W64 2) * W64 4096).toNat
      (((mv.txid' % W64 2) * W64 4096).toNat + (metaBuf mv).length) $$ [Hold]
  · rw [hmaps, metaBuf_length, hoff]
    iapply wm_cells_of_bytes b l _ old (by omega) Hxl.2.1 $$ Hold
  -- the write
  have h0 : 0 ≤ ((mv.txid' % W64 2) * W64 4096).toInt := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  cases hc : K.p.cs with
  | some c =>
    -- crash mode (W1): the meta page's write through the crash invariant, committing
    obtain ⟨hpar, hbuf⟩ := Hxl.2.2 (by rw [hc]; exact fun h => nomatch h)
    have hoff' : ((mv.txid' % W64 2) * W64 4096).toNat = 4096 * (C'.txid % 2) := by
      rw [hoff, hpar]
    wp_apply wp_bWriteMetaC hWC f fd K.p.path dqf sl (metaBuf mv) (DFrac.own 1)
      ((mv.txid' % W64 2) * W64 4096) dqf (dbFd K.p.ino) K.p c hc C' C om xs rfl rfl h0 hns
      hoff' hbuf.symm (metaBuf_length mv) Hxl.1
      $$ [Hfo Hsl Hfd Hm Hxs Hc] as %n %err ⟨%hne, Hfo, Hsl, Hfd, Hc, %om', %ys, %Hys, Hm, Hys⟩
    · iframe #
      rw [← fileOwn_eq, hoff]
      iframe
    obtain ⟨hn, herr⟩ := hne
    subst hn herr
    obtain ⟨hsz', hmaps', hys⟩ := Hys
    rw [hoff]
    rw [metaBuf_length]
    have hyl : ys.length = 4096 := by
      have := congrArg List.length hys; simp only [List.length_map] at this
      rw [this, metaBuf_length]
    ihave Hc : ∃ vf, cellsR b (4096 * (mv.txid'.toNat % 2)) ys.length vf $$ [Hc]
    · rw [hmaps, hyl]
      iapply wm_cells_any b l _ (by omega) $$ Hc
    icases Hc with ⟨%vf, Hc⟩
    icases bMetaCm_osMeta K.p C' C _ om' $$ Hm with ⟨%qm, Hm, Hmb⟩
    iapply cellsR_agree_bytes _ rfl K.p (DFrac.own qm) _ b l (by simp [hmaps', hmaps])
      (DFrac.own 1) (by simp) _ ys (4096 * (mv.txid'.toNat % 2)) vf (by omega) $$ Hos Hm Hys Hc
    iintro Hm Hys Hc
    ihave Hm := Hmb $$ Hm
    icases cellsR_bytes b (ys.map Prod.fst) _ $$ [Hc] with Hc
    · simp only [List.length_map]; iexact Hc
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod Hk $$ %4096 %ys [] Hc Hrc Hnc with ⟨Hnc, HR, HΨ⟩
    · ipureintro
      exact ⟨Or.inr rfl, fun _ => rfl, by rw [if_neg (by decide)]; exact hys⟩
    imodintro
    iframe Hnc
    cases lg with
    | nil => unfold boltLogger; iexfalso; iexact Hlgok
    | ok li =>
    ihave Hfo : fileOwn f fd K.p.path dqf $$ [Hfo]
    · rw [fileOwn_eq]; iexact Hfo
    -- crash mode: `NoSync` is off (`bSyncs`), so the second sync runs, still under `metalock`
    icases bSyncs_some K.db hc $$ Hsy with ⟨#Hns0, -⟩
    ihave %hns0 := typedPointsto_agree_wand _ _ _ _ _ $$ Hns Hns0
    subst hns0
    wp_auto
    wp_apply fdatasync.wp_C hSync K.db f fd K.p c C' C om' (4096 * (mv.txid'.toNat % 2)) ys dqf dqf hc hns
      (by rw [hpar]) (by rw [hys, hbuf])
      $$ [Hf Hfo Hfd Hm Hys] as %e2 ⟨Hf, Hfo, Hfd, %He, %m', %ys', Hm, Hys, %hm2⟩
    · iframe; iframe #
    subst He
    ihave HΨ := HΨ $$ %ys' %hm2.2.2 Hys
    -- the meta synced (still under `metalock`): `metalock`'s synced mark of `C'` (B9)
    ihave #Hmd := BC.core_mode K $$ Hcore
    imod bMeta_syncedB K.B K.N K.db K.p C' [] m' $$ Hmd Hm with ⟨Hm, #Hsy'⟩
    ihave HR := metaR_synced K.B K.db K.p C'.txid $$ [HR]
    · iframe HR Hsy'
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk HR]
    · iexact HR
    try wp_auto
    wp_apply hInc K tx r sm q (W64 1) $$ [Hst] as %_n Hst
    · iframe #; iframe
    try wp_auto
    iapply HΦ
    unfold metaSummed
    iframe Hst Hdb Hme Hmv Hf Hwa Hfo Hfd
    iexists 4096
    isplitl [Hm]
    · iexists m'; rw [if_pos rfl]; iframe; ipureintro; exact ⟨hm2.1.trans hsz', hm2.2.1.trans hmaps'⟩
    iframe
    isplitr
    · ipureintro; exact ⟨Or.inr rfl, fun _ => rfl⟩
    ileft; ipureintro; rfl
  | none =>
  ihave Hm := bMetaCm_to_os hc C' C [] om $$ Hm
  ihave Hxs := (bBytes_none (GF := GF) hc _ _ _).1 $$ Hxs
  wp_apply hWriteAt f fd K.p.path dqf sl (metaBuf mv) (DFrac.own 1)
    ((mv.txid' % W64 2) * W64 4096) dqf (dbFd K.p.ino) om xs rfl h0
    (by rw [hoff]; omega) (by rw [metaBuf_length, hoff]; omega)
    (by rw [metaBuf_length]; decide) (by rw [metaBuf_length]; decide)
    (by rw [metaBuf_length, hoff]; omega)
    $$ [Hfo Hsl Hfd Hm Hxs Hc] as %n %err ⟨Hfo, Hsl, Hfd, %j, %ys, %Hj, Hm, Hys, Hc, Herr⟩
  · iframe #
    rw [← fileOwn_eq, hoff]
    iframe Hfo Hsl Hfd Hm Hxs Hc
  ihave Hys := (bBytes_none (GF := GF) hc _ _ _).2 $$ Hys
  obtain ⟨hjle, hpo, hcut, hres⟩ := Hj
  simp only [metaBuf_length, hoff] at hcut hjle
  have hj01 : j = 0 ∨ j = 4096 := by
    unfold PwCut at hcut
    simp only [osPageSize] at hcut
    omega
  have hys : ys.map Prod.fst = (if j = 0 then xs.map Prod.fst else metaBuf mv) := by
    rw [hoff] at hpo
    exact pwOut_inside_fst om (4096 * (mv.txid'.toNat % 2)) (metaBuf mv) j xs ys
      (by rw [metaBuf_length]; omega) (by rw [metaBuf_length]; exact Hxl.1)
      (by rw [metaBuf_length]; exact hj01) hpo
  have hyl : ys.length = 4096 := by
    have := congrArg List.length hys
    simp only [List.length_map] at this
    rw [this]; split
    · simp [Hxl.1]
    · exact metaBuf_length mv
  have hsize : pwSize om.size (4096 * (mv.txid'.toNat % 2)) j = om.size :=
    pwSize_inside _ _ _ 4096 (by omega) (by omega)
  have hom' : (pwPost om (4096 * (mv.txid'.toNat % 2)) (metaBuf mv).length j).size = om.size ∧
      (pwPost om (4096 * (mv.txid'.toNat % 2)) (metaBuf mv).length j).maps = om.maps :=
    ⟨hsize, by simp only [pwPost, announce_maps]⟩
  rw [hoff]
  generalize pwPost om (4096 * (mv.txid'.toNat % 2)) (metaBuf mv).length j = om' at hom'
  rw [metaBuf_length]
  ihave Hc : ∃ vf, cellsR b (4096 * (mv.txid'.toNat % 2)) ys.length vf $$ [Hc]
  · rw [hmaps, hyl]
    iapply wm_cells_any b l _ (by omega) $$ Hc
  icases Hc with ⟨%vf, Hc⟩
  iapply cellsR_agree_bytes _ rfl K.p (DFrac.own 1) _ b l (by simp [hom'.2, hmaps]) (DFrac.own 1)
    (by simp) _ ys (4096 * (mv.txid'.toNat % 2)) vf (by omega) $$ Hos Hm Hys Hc
  iintro Hm Hys Hc
  icases cellsR_bytes b (ys.map Prod.fst) _ $$ [Hc] with Hc
  · simp only [List.length_map]; iexact Hc
  -- under `FsNoErr` the write lands whole (it ends below `maxBytes`)
  have hne : FsNoErr → j = 4096 := by
    intro hfs
    rcases hres with ⟨h1, -, -⟩ | ⟨-, -, h3⟩
    · rw [metaBuf_length] at h1; exact h1
    · rw [hoff, metaBuf_length] at h3
      have hmb : maxBytes = 0xffffffff000 := rfl
      rcases h3 with h3 | h3
      · exact absurd hfs h3
      · rw [hmb] at h3; omega
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod Hk $$ %j %ys [] Hc Hrc Hnc with ⟨Hnc, HR, HΨ⟩
  · ipureintro; exact ⟨hj01, hne, hys⟩
  imodintro
  iframe Hnc
  ihave HΨ := HΨ $$ %ys %rfl Hys
  -- outside crash mode every version's synced mark holds (`syncedM none`): `metalock`'s back (B9)
  ihave #Hmd := BC.core_mode K $$ Hcore
  ihave #Hreg := bMode_none K.B K.N K.db K.p hc $$ Hmd
  ihave HR := metaR_synced K.B K.db K.p C'.txid $$ [HR]
  · iframe HR
    unfold syncedB
    iexists none
    iframe Hreg
    unfold syncedM; itrivial
  cases lg with
  | nil => unfold boltLogger; iexfalso; iexact Hlgok
  | ok li =>
  cases err with
  | ok ei =>
    -- the write failed: unlock, log, return the error
    have hj : j = 0 ∨ j = 4096 := hj01
    simp only [storageErrOrNil]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk HR]
    · iexact HR
    ihave %Hpos2 := ownSlice_ptr_pos _ _ _
      (show metaBuf mv ≠ [] from List.ne_nil_of_length_pos (by rw [metaBuf_length]; decide)) $$ Hsl
    icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hpos2 $$ Hsl
      with ⟨Hb, Hback⟩
    rw [flatMap_encode_w8]
    icases (metaBuf_hdr sl.ptr mv Hpos2).1 $$ Hb with ⟨Hh, Hrest⟩
    wp_apply hId $$ [Hh] as Hh
    · iframe #; iframe
    rw [show (metaHdr mv).id' = mv.txid' % W64 2 from rfl]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    try wp_auto
    icases Herr with #Herr
    wp_apply wp_boltLog li _ _ [W8 100, W8 100, W8 118] _
      [interface.mkOk Pgid.ty #(mv.txid' % W64 2), interface.mkOk go.int #(W64 4096),
        GoInterface.ok ei] _ iprop(True) _
      (by decide) (by decide) rfl $$ Hlgok [Hsl2] [] [] as Hsl2 -
    · simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
        show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set_cons_succ, List.set_cons_zero]
      iexact Hsl2
    · simp only [List.zip_cons_cons, List.zip_nil_left, Iris.BI.BigSepL.bigSepL_cons,
        Iris.BI.BigSepL.bigSepL_nil]
      isplitr
      · iapply logArgOk_of_argWf; exact pgid_argWf _
      isplitr
      · iapply logArgOk_of_argWf
        apply Perennial.EtcdGrove.fmt.argWf_of_argsWf
        exact .cons_int _ _ _ (.int _) .nil
      isplitr
      · iapply logArgOk_of_fmtErrorOk
        · simp [methodVerbs]
        iapply storageErr_fmt _ $$ Herr
      iempintro
    try wp_auto
    iapply HΦ
    rw [← fileOwn_eq]
    unfold metaSummed
    iframe Hst Hdb Hme Hmv Hf Hwa Hfo Hfd
    iexists j
    isplitl [Hm]
    · iexists _; ihave Hm := bMeta_of_os hc (if j = 4096 then C' else C) [] _ $$ Hm
      iframe; ipureintro; exact hom'
    iframe
    isplitr
    · ipureintro; exact ⟨hj, fun h => nomatch h⟩
    iright
    isplitr
    · ipureintro; exact fun h => nomatch h
    iexact Herr
  | nil =>
    wp_auto
    have hj : j = 4096 := by
      rcases hres with ⟨h1, -, -⟩ | ⟨-, h2⟩
      · rw [metaBuf_length] at h1; exact h1
      · exact absurd rfl h2.1
    ihave Hfo : fileOwn f fd K.p.path dqf $$ [Hfo]
    · rw [fileOwn_eq]; iexact Hfo
    -- the sync (unless `NoSync`), still under `metalock`, then the statistics
    cases ns with
    | true =>
      wp_auto
      wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk HR]
      · iexact HR
      try wp_auto
      wp_apply hInc K tx r sm q (W64 1) $$ [Hst] as %_n Hst
      · iframe #; iframe
      try wp_auto
      iapply HΦ
      unfold metaSummed
      iframe Hst Hdb Hme Hmv Hf Hwa Hfo Hfd
      iexists j
      isplitl [Hm]
      · iexists _; ihave Hm := bMeta_of_os hc (if j = 4096 then C' else C) [] _ $$ Hm
        iframe; ipureintro; exact hom'
      iframe
      isplitr
      · ipureintro; exact ⟨Or.inr hj, fun _ => hj⟩
      ileft; ipureintro; rfl
    | false =>
      wp_auto
      wp_apply fdatasync.wp_plain hSync K.db f fd K.p K.p.ino _ dqf dqf $$ [Hf Hfo Hfd Hm]
        as %e2 ⟨Hf, Hfo, Hfd, ⟨%m', Hm, %Hm'⟩, Hr⟩
      · iframe #; iframe
      icases Hr with (%He | ⟨%He, #Hfe⟩)
      · subst He
        wp_auto
        wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk HR]
        · iexact HR
        try wp_auto
        wp_apply hInc K tx r sm q (W64 1) $$ [Hst] as %_n Hst
        · iframe #; iframe
        try wp_auto
        iapply HΦ
        unfold metaSummed
        iframe Hst Hdb Hme Hmv Hf Hwa Hfo Hfd
        iexists j
        isplitl [Hm]
        · iexists m'; ihave Hm := bMeta_of_os hc (if j = 4096 then C' else C) [] _ $$ Hm
          iframe; ipureintro; exact ⟨Hm'.1.trans hom'.1, Hm'.2.trans hom'.2⟩
        iframe
        isplitr
        · ipureintro; exact ⟨Or.inr hj, fun _ => hj⟩
        ileft; ipureintro; rfl
      · cases e2 with
        | nil => exact absurd rfl He
        | ok e2 =>
        ihave %hgoos : ⌜goosLinux⌝ $$ []
        · iapply goosLinux_of_pkgInit $$ Hpkg
        ihave %hgoarch : ⌜goarchAmd64⌝ $$ []
        · iapply goarchAmd64_of_pkgInit $$ Hpkg
        unfold goosLinux at hgoos
        unfold goarchAmd64 at hgoarch
        wp_auto
        wp_apply sync.Mutex.wp_Unlock _ _ (metaR K.B K.db K.p) $$ [$Hsync $Hml $Hlk HR]
        · iexact HR
        try wp_auto
        try rw [hgoos, hgoarch]
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl3 ⟨Hsl3, -⟩
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 115, W8 115, W8 118] _
          [interface.mkOk go.string #(go!"linux"), interface.mkOk go.string #(go!"amd64"),
            GoInterface.ok e2] _ iprop(True) _
          (by decide) (by decide) rfl $$ Hlgok [Hsl3] [] [] as Hsl3 -
        · simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl,
            show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl, List.set_cons_succ, List.set_cons_zero]
          iexact Hsl3
        · ihave #Hfmt := storageErr_fmt _ $$ Hfe
          log_args_ok
        try wp_auto
        iapply HΦ
        unfold metaSummed
        iframe Hst Hdb Hme Hmv Hf Hwa Hfo Hfd
        iexists j
        isplitl [Hm]
        · iexists m'; ihave Hm := bMeta_of_os hc (if j = 4096 then C' else C) [] _ $$ Hm
          iframe; ipureintro; exact ⟨Hm'.1.trans hom'.1, Hm'.2.trans hom'.2⟩
        iframe
        isplitr
        · ipureintro; exact ⟨Or.inr hj, fun _ => hj⟩
        iright
        isplitr
        · ipureintro; exact fun h => nomatch h
        iexact Hfe

end proof

end bbolt
end EtcdGrove
end Perennial
