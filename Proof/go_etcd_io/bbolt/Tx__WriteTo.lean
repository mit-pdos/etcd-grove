/-
**`Tx.WriteTo` for a read transaction** (session S4, D-I6 of `notes/bbolt-integration-plan.md`):
the reader's `WriteFlag` is zero, so the database's own `*os.File` is read; the two meta pages are
built in a page buffer from the reader's meta copy (`wtM`) and written; then `io.CopyN` copies the
file's pages `[2, hwm)` through an `io.SectionReader`, each `pread` seeing the store's bytes of the
reader's view and freelist page (`store_rd_acc`, an accessor of `os.heldAcc`); the bytes written
are an image of the reader's data (`writeTo_fileOK`, `wt_bridge`), with the receipt of its txid.
-/
module

public import Spec.go_etcd_io.bbolt.Tx__WriteTo
public import Proof.go_etcd_io.bbolt.Read.SizeFields
public import Spec.go_etcd_io.bbolt.internal.common.Page__SetFlags
public import Spec.go_etcd_io.bbolt.internal.common.Page__SetId
public import Spec.go_etcd_io.bbolt.internal.common.Page__Meta
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Txid
public import Spec.go_etcd_io.bbolt.internal.common.Meta__DecTxid
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Sum64
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetChecksum
public import Spec.fmt.ErrorfPlain
public import Spec.io.NewSectionReader
public import Spec.os.File__ReadAt
public import Proof.os.ReaderAt
public import Proof.go_etcd_io.bbolt.Read.WriteTo
public import Proof.go_etcd_io.bbolt.Commit.MetaPage
import all Spec.go_etcd_io.bbolt.Api
import all Spec.go_etcd_io.bbolt.Tx__Size

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- Keep the bound at which a failed write was attempted. The bound used by `CopyN`
is exactly the end of this image. -/
private theorem writer_broken_bound (w : GoInterfaceOk) (L : Nat)
    (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF) :
    ∀ (ok ok' : List w8 → Prop), (∀ out, ok' out → ok out) →
    io.writerOkLeIf w L Wr B http.errStrOk ok ⊢ io.writerOkLeIf w L Wr
      (fun out xs => iprop(B out xs ∗ ⌜out.length + xs.length ≤ L⌝)) http.errStrOk ok' := by
  intro ok ok' imp
  unfold io.writerOkLeIf
  iintro #Hw !> %p %dq %chunk %bs %c %hle %Φ !> Hpre HΦ
  iapply Hw $$ %p %dq %chunk %bs %c %(And.intro hle.1 (imp _ hle.2)) Hpre
  inext
  iintro %n %err ⟨Hp, Hr⟩
  iapply HΦ
  iframe Hp
  icases Hr with (H | ⟨%hne, Hfmt, HE, Hr⟩)
  · ileft; iexact H
  iright
  iframe Hfmt HE %hne
  icases Hr with (⟨%hlt, HB⟩ | H)
  · ileft; isplitr
    · ipureintro; exact hlt
    isplitl [HB]
    · iexact HB
    ipureintro; exact hle.1
  iright; iexact H

theorem Tx.WriteTo.wp_proofExact (wp_Pgid : internal.common.Meta.Pgid.spec (GF := GF) (hG := hG))
    (wp_SetFlags : internal.common.Page.SetFlags.spec (GF := GF) (hG := hG))
    (wp_Meta : internal.common.Page.Meta.spec (GF := GF) (hG := hG))
    (wp_SetId : internal.common.Page.SetId.spec (GF := GF) (hG := hG))
    (wp_Txid : internal.common.Meta.Txid.spec (GF := GF) (hG := hG))
    (wp_DecTxid : internal.common.Meta.DecTxid.spec (GF := GF) (hG := hG))
    (wp_Sum64 : internal.common.Meta.Sum64.spec (GF := GF) (hG := hG))
    (wp_SetChecksum : internal.common.Meta.SetChecksum.spec (GF := GF) (hG := hG))
    (wp_ErrorfPlain : fmt.ErrorfPlain.spec (GF := GF) (hG := hG))
    (wp_NSR : io.NewSectionReader.spec (GF := GF) (hG := hG))
    (wp_CopyN : io.CopyN.specIf (GF := GF) (hG := hG))
    (hRead : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      os.File.ReadAt.specRacyLt (GF := GF) (hG := hG)) :
    Tx.WriteTo.specExact (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q D w Wr B c bs₀ Tb hplain
  wp_start as ⟨Ht, #Hle, Hstart⟩
  ihave Ht : boltTx tx γ (q.half + q.half) (TxView.ro D) $$ [Ht]
  · rw [Qp.half_add_half]; iexact Ht
  icases ((boltTx_fractional (GF := GF) tx γ (TxView.ro D)).fractional q.half q.half).1 $$ Ht
    with ⟨Ht1, Ht2⟩
  iunfold boltTx at Ht2
  icases (boltTx_rdTx _ _ tx _ _ rfl).1 $$ Ht2 with ⟨%db', Hr, #Hdb'⟩
  icases rdTx_wt_acc _ _ tx _ _ $$ Hr with ⟨%K, %v, %mv, %k, %m, %l, %fx, %HK, #Hcore, ⟨%rg, #Hreg, #Hvo⟩, Hwf, Hme,
    Hmv, Hdb, #HC, Hk, Hfile, Hmap, Hcl⟩
  obtain ⟨hKB, hKN, hTv⟩ := HK
  ihave %hvle : ⌜v.txid ≤ Tb⌝ $$ []
  · iunfold boltTxLe at Hle
    iapply boltTxLeDef_agree _ tx Tb rg v
    iframe Hle Hreg Hvo
  ihave #Hcore' : isBoltCoreP K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.core; iexact Hcore
  unfold isBoltCoreP
  icases Hcore' with ⟨#Hdbl, #Ht0, %Ht0, #Hpkg, #Hos, #Hfix, ⟨%γHml, #Hml⟩, #Hmm, #Hsl, #Hpi, #Hti, -⟩
  ihave #Hfix' := Hfix
  iunfold dbFixed at Hfix'
  icases Hfix' with ⟨#Hps, -⟩
  ihave #Hpkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  iunfold rdxFile at Hfile
  icases Hfile with ⟨%f, Hff, %hfn, %ti, #Hti0, %fn, Hfo, Hfd⟩
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_slice_make2 (V := w8) $$ [] as %sl ⟨Hbuf, -⟩
  · ipureintro; decide
  rw [show (zero_val w8 : w8) = W8 0 from rfl]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbuf
  ihave %Hpos := ownSlice_ptr_pos _ _ _ (List.ne_nil_of_length_pos (by rw [List.length_replicate]; decide)) $$ Hbuf
  have hslen : sl.len.toNat = 4096 := by
    have h1 := Hlen.1; have h2 := Hlen.2
    rw [List.length_replicate] at h1; simp only [sint.nat] at h1
    word
  try wp_auto
  have hb : sint.Z sl.len = (sl.len.toNat : Int) := by word
  rw [hb, show sint.Z (W64 0) = 0 from rfl,
    ite_eq_left (show (0 : Int) ≤ 0 ∧ (0 : Int) < (sl.len.toNat : Int) by omega),
    sliceIndexRef_byte _ _ Hpos (by omega), loc_add_0]
  icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hpos $$ Hbuf
    with ⟨Hb, Hback⟩
  rw [flatMap_encode_w8]
  icases zeroPage_meta sl.ptr Hpos $$ Hb with ⟨%Hmax, Hh, Hm0, Hz⟩
  try wp_auto
  wp_apply wp_SetFlags $$ [Hh] as Hh
  · iframe #; iframe
  ihave Hb := (pageBuf_typed sl.ptr (wtHdr (W64 0)) _ Hpos).2 $$ [Hh Hm0 Hz]
  · iframe
  ihave Hbuf := Hback $$ %(encode (wtHdr (W64 0)) ++ encode (decode (List.replicate 64 (W8 0)) : Meta) ++
      List.replicate 4016 (W8 0)) %(by rw [List.length_append, List.length_append, ByteEncoding.encode_length, ByteEncoding.encode_length, List.length_replicate, List.length_replicate]) [Hb]
  · rw [flatMap_encode_w8]; iexact Hb
  try wp_auto
  ihave #HC' := HC
  iunfold rdxC at HC'
  icases HC' with ⟨%C, #Hrc, %HCf⟩
  obtain ⟨hCok, hCtree, hCtx1, hChwm, hmvC, hvC, hfxC⟩ := HCf
  have hmvtx : mv.txid'.toNat = C.txid := by rw [hmvC]; exact hCok.2.2.2.2.2.2.1.1
  -- (#88 W3e) the image fits in `boltMaxMapSize`: every prefix written is within the writer's bound
  have hhwm : C.hwm * 4096 ≤ boltMaxMapSize := hChwm
  have hpg : mv.pgid'.toNat = C.hwm := by rw [hmvC]; exact hCok.2.2.2.2.2.2.1.2.2.1
  have h2 : 3 ≤ C.hwm := by
    obtain ⟨⟨hwf, -⟩, -⟩ := hCtree
    cases hwf with
    | page _ _ h2 h3 _ _ _ _ => omega
  icases Hstart $$ %(C.hwm * 4096)
      %iprop(tx.[Tx, go!"meta"] ↦{DFrac.own q.half} m ∗ m ↦{DFrac.own q.half} mv)
      %hhwm [Hme Hmv] with ⟨⟨Hme, Hmv⟩, #Hwr, HWr⟩
  · unfold Tx.Size.specExact.measured
    iexists m, mv, DFrac.own q.half
    iframe Hme Hmv
    isplitr
    · ipureintro; rw [hpg]
    iintro Hme Hmv
    iframe Hme Hmv
  ihave IH : (∃ (i : Nat), "id" ∷ id_ptr ↦ W64 (i : Int) ∗ "%hk" ∷ ⌜i ≤ 2⌝ ∗
      "n" ∷ n_ptr ↦ W64 ((4096 * i : Nat) : Int) ∗
      "Hbuf" ∷ (∃ (hid : w64) (mm : Meta),
        sl ↦* (encode (wtHdr hid) ++ encode mm ++ List.replicate 4016 (W8 0))) ∗
      "HWr" ∷ (∃ cw : Bool, Wr cw (bs₀ ++ wtPre mv i) ∗ ⌜0 < i → cw = true⌝) ∗
      "Hme" ∷ tx.[Tx, go!"meta"] ↦{DFrac.own q.half} m ∗ "Hmv" ∷ m ↦{DFrac.own q.half} mv ∗
      "buf" ∷ buf_ptr ↦ sl ∗ "page" ∷ page_ptr ↦ sl.ptr ∗ "tx" ∷ tx_ptr ↦ tx : IProp GF)
      $$ [id n Hbuf HWr Hme Hmv buf page tx]
  · iexists 0; simp only [named]
    iframe id Hme Hmv buf page tx
    isplitr
    · ipureintro; omega
    isplitl [n]
    · rw [show W64 ((4096 * 0 : Nat) : Int) = zero_val w64 from rfl]; iexact n
    isplitl [Hbuf]
    · iexists _, _; iexact Hbuf
    iexists c
    simp only [wtPre, ↓reduceIte, List.append_nil]
    iframe; ipureintro; omega
  wp_for IH
  have hi2 : uint.Z (W64 (i : Int)) = (i : Int) := by word
  rw [hi2, show uint.Z (W64 1) = 1 from rfl]
  by_cases hil : (i : Int) ≤ 1
  · rw [decide_eq_true hil]
    simp only [↓reduceIte]
    have hi : i < 2 := by omega
    icases Hbuf with ⟨%hid, %mm, Hbuf⟩
    icases ownSlice_bytes_acc go.uint8 (.scalar _ _ .isPlainScalar_uint8) _ _ _ Hpos $$ Hbuf
      with ⟨Hb, Hback⟩
    rw [flatMap_encode_w8]
    icases (pageBuf_typed sl.ptr (wtHdr hid) mm Hpos).1 $$ Hb with ⟨Hh, Hm0, Hz⟩
    try wp_auto
    wp_apply wp_Meta sl.ptr Hpos (by omega)
    try wp_auto
    wp_apply wp_SetId $$ [Hh] as Hh
    · iframe #; iframe
    try wp_auto
    wp_apply wp_Txid $$ [m] as m
    · iframe #; iframe
    try wp_auto
    have hl16 : 0 < (sl.ptr +ₗ (16 : Int)).addr := by simp only [Loc.add]; omega
    by_cases ht : mv.txid' % W64 2 = W64 (i : Int)
    have hw : wtM mv i = mv := by unfold wtM; rw [ite_eq_left ((wtM_test mv i hi).1 ht)]
    rw [decide_eq_true ht]
    ihave Hm0 : (sl.ptr +ₗ 16) ↦ wtM mv i $$ [Hm0]
    · rw [hw]; iexact Hm0
    try wp_auto
    rotate_left
    rw [decide_eq_false ht]
    try wp_auto
    wp_apply wp_Meta sl.ptr Hpos (by omega)
    try wp_auto
    wp_apply wp_DecTxid $$ [Hm0] as Hm0
    · iframe #; iframe
    ihave Hm0 : (sl.ptr +ₗ 16) ↦ wtM mv i $$ [Hm0]
    · have hw : wtM mv i = metaDec mv := by
        unfold wtM; rw [ite_eq_right (fun h => ht ((wtM_test mv i hi).2 h))]
      rw [hw]; unfold metaDec; iexact Hm0
    try wp_auto
    all_goals
      wp_apply wp_Meta sl.ptr Hpos (by omega)
      try wp_auto
      wp_apply wp_Sum64 (sl.ptr +ₗ 16) (wtM mv i) (DFrac.own 1) hl16 $$ [Hm0] as Hm0
      · iframe #; iframe
      try wp_auto
      wp_apply wp_Meta sl.ptr Hpos (by omega)
      try wp_auto
      wp_apply wp_SetChecksum $$ [Hm0] as Hm0
      · iframe #; iframe
      try wp_auto
      -- the page is `metaBuf (wtM mv i)`
      have h1 : 1 ≤ mv.txid'.toNat := by omega
      icases internal.common.typedPointsto_of_eq _ _ (metaHdr (wtM mv i)) _ $$ [Hh] with Hh
      · iframe; ipureintro; rw [← wtM_hdr mv i hi h1]; rfl
      icases internal.common.typedPointsto_of_eq _ _ (metaSummed (wtM mv i)) _ $$ [Hm0] with Hm0
      · iframe; ipureintro; rfl
      ihave Hb := (pageBuf_typed sl.ptr _ _ Hpos).2 $$ [Hh Hm0 Hz]
      · iframe
      rw [← metaBuf_eq_buf]
      ihave Hsl := Hback $$ %(metaBuf (wtM mv i)) %(by rw [metaBuf_length, List.length_append, List.length_append, ByteEncoding.encode_length, ByteEncoding.encode_length, List.length_replicate]) [Hb]
      · rw [flatMap_encode_w8]; iexact Hb
      icases HWr with ⟨%cw, HWr, %hcw⟩
      ihave #Hwr' := Hwr
      iunfold io.writerOkLeIf at Hwr'
      have hLmSize : (bs₀ ++ wtPre mv i).length + (metaBuf (wtM mv i)).length ≤
          bs₀.length + 8192 := by
        have hpl : (wtPre mv i).length ≤ 4096 := by
          unfold wtPre
          split
          · simp
          · split
            · exact Nat.le_of_eq (wtMeta0_length mv)
            · exact absurd hi (by omega)
        rw [List.length_append, metaBuf_length, Nat.add_assoc]
        omega
      have hLm : (bs₀ ++ wtPre mv i).length + (metaBuf (wtM mv i)).length ≤
          bs₀.length + C.hwm * 4096 := by omega
      wp_apply Hwr' $$ %_ %_ %_ %_ %_ %(And.intro hLm (by
        intro he; rw [List.length_append] at he; omega)) [Hsl HWr] as %nn %werr ⟨Hsl, Hres⟩
      · iframe
      icases Hres with (⟨%hok, HWr⟩ | ⟨%hne, #Hwe, -, Hres⟩)
      rotate_left
      · -- the meta page's write failed
        rcases werr with wi | _
        rotate_left
        · exact absurd rfl hne
        try wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        ihave #Hwe' := fmtErrorOkOrNil_ne _ (by simp) $$ Hwe
        ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
        · iPkgInit
        -- (F2b-2 (a), 2026-12-05) no `%w`: an `*errors.errorString` (`ErrorfPlain`), whose `errStrOk` follows
        wp_apply (wp_ErrorfPlain _ _ _ _ (by refine ⟨_, rfl, ?_⟩; decide)) $$ [$Hsl2] as %ex ⟨-, %emsg, -, -, #HeM⟩
        · iframe; iframe #
          fmt_args_ok
          · -- the page id, a `Pgid` (a named `uint64` without methods): `ArgWf` (since fmtmodel the
            -- non-method-verb integer case asks for a method)
            ileft; ipureintro
            refine Perennial.EtcdGrove.fmt.argWf_of_argsWf (_root_.Perennial.fmt.ArgsWf.cons_int _ (uint.Z (W64 (i : Int))) []
              (_root_.Perennial.fmt.IntArgValue.named _ _ (uint.Z (W64 (i : Int))) ?_ ?_
                (_root_.Perennial.fmt.NoFmtMethods.of_methodSetIs_nil _) ?_) _root_.Perennial.fmt.ArgsWf.nil)
            · simp [_root_.Perennial.fmt.IsIntType, internal.common.Pgid.ty, go.int, go.int64, go.int32,
                go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8]
            · rw [go.is_underlying]; simp [_root_.Perennial.fmt.IsIntType]
            · rw [go.is_underlying]; exact .uint64 _
          iunfold fmtErrorOk at Hwe'
          icases Hwe' with ⟨%hwe, #Hwm⟩
          iright; ileft
          isplitr
          · iexact Hwm
          · ipureintro; exact hwe
        try wp_auto
        wp_for_post
        try wp_auto
        ihave Ht : Tx.Size.specExact.measured tx (C.hwm * 4096) (boltTx tx γ q (TxView.ro D))
            $$ [Ht1 Hcl Hwf Hme Hmv Hdb Hk Hff Hfo Hfd Hmap]
        · unfold Tx.Size.specExact.measured
          iexists m, mv, DFrac.own q.half
          iframe Hme Hmv
          isplitr
          · ipureintro; rw [hpg]
          iintro Hme Hmv
          ihave Ht2 := Hcl $$ Hwf Hme Hmv Hdb Hk [Hff Hfo Hfd] Hmap
          · iunfold rdxFile
            iexists f
            iframe Hff
            isplitr
            · ipureintro; exact hfn
            iexists ti
            iframe Hti0
            iexists fn
            iframe
          ihave Ht2 : boltTx tx γ q.half (TxView.ro D) $$ [Ht2]
          · iunfold boltTx
            iapply (boltTx_rdTx _ _ tx _ _ rfl).2
            iexists db'
            iframe; iframe #
          ihave Ht := ((boltTx_fractional (GF := GF) tx γ (TxView.ro D)).fractional q.half q.half).2
            $$ [Ht1 Ht2]
          · iframe
          have hqq : boltTx (GF := GF) tx γ (q.half + q.half) (TxView.ro D) ⊢
              boltTx tx γ q (TxView.ro D) := by
            rw [Qp.half_add_half]
          ihave Ht := hqq $$ Ht
          iexact Ht
        iapply HΦ
        iexists (C.hwm * 4096)
        iframe Ht
        iright
        isplitr
        · ipureintro; simp
        isplitr
        · iapply http.errorString_errStrOk $$ HeM
        icases Hres with (⟨-, HB⟩ | ⟨-, HWr⟩)
        · iright; iexists _, _; iframe HB
          ipureintro; omega
        · ileft
          iexists (wtPre mv i ++ metaBuf (wtM mv i))
          rw [← List.append_assoc]
          iframe HWr
          ipureintro; rw [List.length_append] at hLmSize ⊢; omega
      · -- the page written
        obtain ⟨hew, hnn⟩ := hok
        subst hew
        rw [metaBuf_length] at hnn
        try wp_auto
        wp_for_post
        iframe
        iexists (i + 1)
        have hnn' : nn = W64 4096 := by
          apply BitVec.eq_of_toNat_eq
          have : sint.Z nn = 4096 := hnn
          simp only [sint.Z] at this; word
        subst hnn'
        have hi01 : i = 0 ∨ i = 1 := by omega
        rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by rcases hi01 with rfl | rfl <;> rfl,
          show W64 ((4096 * i : Nat) : Int) + W64 4096 = W64 ((4096 * (i + 1) : Nat) : Int) by
            rcases hi01 with rfl | rfl <;> rfl]
        simp only [named]
        iframe
        isplitr
        · ipureintro; omega
        isplitl [Hsl]
        · iexists (W64 (i : Int)), (metaSummed (wtM mv i))
          rw [metaBuf_eq_buf, ← wtHdr_eq mv i hi h1] at *
          iexact Hsl
        iexists true
        isplitl [HWr]
        · have hpre : wtPre mv i ++ metaBuf (wtM mv i) = wtPre mv (i + 1) := by
            rcases hi01 with rfl | rfl
            · simp only [wtPre, ↓reduceIte, List.nil_append, wtMeta0_eq]; rfl
            · simp only [wtPre, wtMetas, wtMeta1_eq]; rfl
          rw [List.append_assoc, hpre]; iexact HWr
        ipureintro; intro; rfl
  · rw [decide_eq_false hil]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hi : i = 2 := by omega
    subst hi
    try wp_auto
    -- the size: the high-water mark's pages
    wp_apply (Tx.Size.wp_proofFields wp_Pgid tx m K.db mv _ _) $$ [Hme Hmv Hdb] as ⟨Hme, Hmv, Hdb⟩
    · iframe; iframe #
    try wp_auto
    have hoff : (W64 4096 * W64 2 : w64) = W64 8192 := rfl
    rw [hoff]
    have e1 : (mv.pgid' * W64 4096 : w64).toNat = C.hwm * 4096 := by
      rw [BitVec.toNat_mul, hpg, show (W64 4096 : w64).toNat = 4096 from rfl]
      omega
    have hsz : (mv.pgid' * W64 4096 - W64 8192 : w64).toNat = (C.hwm - 2) * 4096 := by
      rw [BitVec.toNat_sub, e1, show (W64 8192 : w64).toNat = 8192 from rfl]
      omega
    have hszZ : sint.Z (mv.pgid' * W64 4096 - W64 8192 : w64) = ((C.hwm - 2) * 4096 : Nat) := by
      have : (mv.pgid' * W64 4096 - W64 8192 : w64).toNat < 2 ^ 63 := by rw [hsz]; omega
      simp only [sint.Z]; word
    -- the section reader of the file's pages from slot 2
    wp_apply wp_NSR ⟨go.GoType.PointerType os.File.ty, #f⟩ (W64 8192)
      (mv.pgid' * W64 4096 - W64 8192) (by decide) (by rw [hszZ]; omega)
      (by rw [hsz]; simp only [show (W64 8192 : w64).toNat = 8192 from rfl]; omega) as %sr Hsr
    try wp_auto
    -- the file's inode is the database's
    ihave #Ht0' := Ht0
    iunfold t0At at Ht0'
    icombine Ht0' Hti0 gives %hti
    obtain ⟨-, hti⟩ := hti
    subst hti
    -- `io.EOF`
    ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave #Heof := io.eof_of_init $$ Hio
    iunfold errors.newVar at Heof
    icases Heof with ⟨%eofl, #Heof, #HeofM⟩
    -- (F2b-2's chain) `io.EOF`'s `errStrOk`, and `syscall`'s initialization: the file's errors
    icases HeofM with ⟨-, #HeofM⟩
    ihave #HeofOk := http.errorString_errStrOk eofl _ $$ HeofM
    ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
    · iPkgInit
    -- the reader's `pread`s see the store's bytes of its view and freelist page
    have hE : ↑(pagesN K.N) ⊆ (⊤ : CoPset) := CoPset.subseteq_top
    ihave #Hacc : os.heldAcc K.p.ino (wtRs C.pages fx)
        iprop(k ↪[K.B.rds]{DFrac.own q.half.half} (⟨v, fx⟩ : RdInfo) ∗
          ghostVar K.B.map (QpMul q.half sync.rfrac).half.half (some (v.base, l) : MapSt))
        (⊤ \ ↑(pagesN K.N)) $$ []
    · iunfold os.heldAcc
      imodintro
      iintro ⟨Hk, Hmap⟩
      imod store_rd_acc K.B K.N K.p ⊤ hE k v fx _ _ _ _ $$ [Hk Hmap] with ⟨%rs, Hrs, %Hrs, Hclose⟩
      · iframe; iframe #
      imodintro
      iexists rs
      iframe Hrs
      isplitr
      · ipureintro
        rw [hvC] at Hrs
        exact wtRs_held _ _ rs Hrs.1 Hrs.2
      iintro Hrs
      iapply Hclose $$ Hrs
    have hosE : ↑osN ⊆ (⊤ \ ↑(pagesN K.N) : CoPset) := fun x hx =>
      CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp => Ht0.2.2 x ⟨nclose_subseteq K.N "pages" x hp, hx⟩⟩
    ihave #Hrd := os.File.readerAtOk (hRead) f fn.1 fn.2 (DFrac.own (QpMul q.half sync.rfrac).half)
      (DFrac.own (QpMul q.half sync.rfrac).half) (dbFd K.p.ino) (wtRs C.pages fx) _
      (⊤ \ ↑(pagesN K.N)) _ rfl hosE (by intro ii T h _; cases h; exact ⟨eofl, rfl⟩)
      $$ Hos Heof Hacc Hsys HeofOk
    icases HWr with ⟨%cw, HWr, %hcw⟩
    have hcw' : cw = true := hcw (by omega)
    subst hcw'
    rw [show wtPre mv 2 = wtMetas mv from rfl]
    rw [← fileOwn_eq] at *
    ihave %htx := preceipt_lt _ $$ Hrc
    have htx2 : C.txid < 2 ^ 63 := by have := Ht0.1.2; omega
    -- The reader may consume the last bytes before the call to Write returns.
    have hImage (ys : List w8) (hyl : ys.length = (C.hwm - 2) * 4096)
        (hHd : ∀ j x, ys[j]? = some x →
          ∀ b, os.heldByte (wtRs C.pages fx) ((W64 8192 : w64).toNat + j) b → x = b) :
        boltImage (wtMetas mv ++ ys) D ∧ boltImageLe (wtMetas mv ++ ys) Tb := by
      have hD : D = treeData C := by
        have h := congrArg TxView.base hTv
        simp only [TxView.ro] at h
        rw [h, hvC]; rfl
      have hy : ∀ j x, ys[j]? = some x → ∀ b, os.heldByte (wtRs C.pages fx) (8192 + j) b → x = b :=
        fun j x hx => hHd j x hx
      obtain ⟨hpgb, hys, hfl⟩ := wt_bridge C fx ys hCtree hfxC hyl hy
      rw [hmvC, hD]
      obtain ⟨-, -, himg, hm, -, -, htxw, -⟩ :=
        writeTo_image C (wtG ys) ys hCok hCtree hCtx1 hyl hpgb hys hfl
      have hvtx : v.txid = C.txid := by rw [hvC]; rfl
      constructor
      · unfold boltImage
        exact writeTo_fileOK C (wtG ys) ys hCok hCtree hCtx1 htx2 (by omega) hyl hpgb hys hfl
      · unfold boltImageLe
        intro C' h' hm'
        have := fileImage_txid_le _ (wtSt C) C' himg hm h' hm'
        omega

    have hEnd : (bs₀ ++ wtMetas mv).length + (mv.pgid' * W64 4096 - W64 8192 : w64).toNat =
        bs₀.length + C.hwm * 4096 := by rw [List.length_append, wtMetas_length, hsz]; omega
    ihave #HwrC := writer_broken_bound w _ Wr B _
      (fun out => ∃ ys, out = (bs₀ ++ wtMetas mv) ++ ys ∧ ∀ j x, ys[j]? = some x →
        ∀ b, os.heldByte (wtRs C.pages fx) ((W64 8192 : w64).toNat + j) b → x = b)
      (by
        intro out ho he
        obtain ⟨ys, rfl, hys⟩ := ho
        rw [List.length_append, List.length_append, wtMetas_length] at he
        rw [List.append_assoc, List.drop_left]
        exact hImage ys (by omega) hys) $$ Hwr
    wp_apply wp_CopyN w Wr _ true (bs₀ ++ wtMetas mv) sr _ (W64 8192) _
      iprop(os.ownFile f fn.1 fn.2 (DFrac.own (QpMul q.half sync.rfrac).half) ∗
        osFd fn.1 (DFrac.own (QpMul q.half sync.rfrac).half) (dbFd K.p.ino) ∗
        (k ↪[K.B.rds]{DFrac.own q.half.half} (⟨v, fx⟩ : RdInfo) ∗
          ghostVar K.B.map (QpMul q.half sync.rfrac).half.half (some (v.base, l) : MapSt)))
      (fun i x => ∀ b, os.heldByte (wtRs C.pages fx) i b → x = b) http.errStrOk hplain
      (by rw [hszZ]; omega)
      $$ [HWr Hsr Hfo Hfd Hk Hmap] as %wn %cerr ⟨⟨Hfo, Hfd, Hk, Hmap⟩, #HcE, Hres⟩
    · rw [← fileOwn_eq, hEnd]; simp only; iframe; iframe #
    try wp_auto
    -- the reader back
    ihave Ht : Tx.Size.specExact.measured tx (C.hwm * 4096) (boltTx tx γ q (TxView.ro D))
        $$ [Ht1 Hcl Hwf Hme Hmv Hdb Hk Hff Hfo Hfd Hmap]
    · unfold Tx.Size.specExact.measured
      iexists m, mv, DFrac.own q.half
      iframe Hme Hmv
      isplitr
      · ipureintro; rw [hpg]
      iintro Hme Hmv
      ihave Ht2 := Hcl $$ Hwf Hme Hmv Hdb Hk [Hff Hfo Hfd] Hmap
      · iunfold rdxFile
        iexists f
        iframe Hff
        isplitr
        · ipureintro; exact hfn
        iexists (K.t0, K.p.ino)
        iframe Hti0
        iexists fn
        rw [fileOwn_eq]; simp only
        iframe
      ihave Ht2 : boltTx tx γ q.half (TxView.ro D) $$ [Ht2]
      · iunfold boltTx
        iapply (boltTx_rdTx _ _ tx _ _ rfl).2
        iexists db'
        iframe; iframe #
      ihave Ht := ((boltTx_fractional (GF := GF) tx γ (TxView.ro D)).fractional q.half q.half).2
        $$ [Ht1 Ht2]
      · iframe
      have hqq : boltTx (GF := GF) tx γ (q.half + q.half) (TxView.ro D) ⊢ boltTx tx γ q (TxView.ro D) := by
        rw [Qp.half_add_half]
      ihave Ht := hqq $$ Ht
      iexact Ht
    icases Hres with (⟨%c', %ys, HWr, %Hys⟩ | ⟨%hne, HB⟩)
    rotate_left
    · -- a `Write` failed, the writer broken
      rcases cerr with ci | _
      rotate_left
      · exact absurd rfl hne
      try wp_auto
      iapply HΦ
      iexists (C.hwm * 4096)
      iframe Ht
      iright
      isplitr
      · ipureintro; simp
      isplitr
      · icases HcE with (#H | #H) <;> iexact H
      iright
      icases HB with ⟨%out, %xs, HB, %hbound⟩
      iexists out, xs
      iframe HB
      ipureintro; exact hbound
    obtain ⟨hwnl, hylen, hHd, herr, hc'⟩ := Hys
    have hc'' : c' = true := by rcases hc' with h | ⟨h, -⟩ <;> exact h
    subst hc''
    rcases cerr with ci | _
    · -- the copy failed
      try wp_auto
      iapply HΦ
      iexists (C.hwm * 4096)
      iframe Ht
      iright
      isplitr
      · ipureintro; simp
      isplitr
      · icases HcE with (#H | #H) <;> iexact H
      ileft
      iexists (wtMetas mv ++ ys)
      rw [← List.append_assoc]
      iframe HWr
      ipureintro
      have hshort : ys.length ≠ _ := mt herr.2 (by simp)
      rw [List.length_append, wtMetas_length]
      omega
    · -- the copy succeeded
      have hyl : ys.length = (C.hwm - 2) * 4096 := by rw [← hsz]; exact herr.1 rfl
      try wp_auto
      iapply HΦ
      iexists (C.hwm * 4096)
      iframe Ht
      ileft
      iexists (wtMetas mv ++ ys)
      rw [← List.append_assoc]
      iframe HWr
      obtain ⟨him, hle⟩ := hImage ys hyl hHd
      ipureintro
      refine ⟨rfl, him, hle, ?_, hhwm⟩
      rw [List.length_append, wtMetas_length, hyl]; omega

theorem Tx.WriteTo.wp_proof (h : Tx.WriteTo.specExact (GF := GF) (hG := hG)) :
    Tx.WriteTo.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q D w Wr B c bs₀ Tb hplain
  iintro %Φ ⟨Ht, #Hle, #Hw, HWr⟩ HΦ
  wp_apply (h tx γ q D w Wr B c bs₀ Tb hplain) $$ [$Ht $Hle HWr] as %n %err ⟨%size, Ht, Hr⟩
  · iintro %size %P %hsize Hm
    ihave HP := Tx.Size.specExact.measured.release tx size P $$ Hm
    iframe HP HWr
    iapply io.writerOkLe.writerOkLeIf
    iapply io.writerOkLe_mono w _ _ Wr B http.errStrOk (Nat.add_le_add_left hsize _) $$ Hw
  ihave Ht := Tx.Size.specExact.measured.release tx size _ $$ Ht
  iapply HΦ
  iframe Ht
  icases Hr with (⟨%bs, HWr, %h⟩ | ⟨%hne, HE, Hr⟩)
  · ileft; iexists bs; iframe HWr
    ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans (Nat.le_of_eq h.2.2.2.1) h.2.2.2.2⟩
  iright
  iframe HE %hne
  icases Hr with (⟨%bs, HWr, -⟩ | ⟨%out, %xs, HB, -⟩)
  · ileft; iexists bs; iexact HWr
  iright; iexists out, xs; iexact HB

end proof

end bbolt
end EtcdGrove
end Perennial
