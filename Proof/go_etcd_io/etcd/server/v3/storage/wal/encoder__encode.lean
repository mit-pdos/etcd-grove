/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/encoder__encode.lean`: over a guarded
stream (`encoder.encode.specG`, `encoder__encodeG.lean`), the length-bounded `spec` its instance
(`io.writerStream_P`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encode
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeG
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.prepareDataWithPadding
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.write
public import Spec.go_etcd_io.etcd.pkg.v3.crc.digest__Write
public import Spec.go_etcd_io.etcd.pkg.v3.crc.digest__Sum32
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedRecord
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- `encodeFrameSize`'s length word as `wp_auto` leaves it. -/
theorem efs_fst_eq (n : Nat) : (encodeFrameSize n).1 = (if ¬ framePad n = 0 then
    BitVec.ofNat 64 n ||| (128#64 ||| BitVec.ofNat 64 (framePad n)) <<< 56 else BitVec.ofNat 64 n) := rfl

/-- The frame `write` is given is the record's frame. -/
theorem enc_ok_frame {ok : List w8 → Prop} (out pend : List w8) (x : WalRec)
    (h : ok (out ++ pend ++ frame (walRecEnc x))) :
    ok (out ++ pend ++ u64Le (encodeFrameSize (recEnc (recOf x)).length).1 ++
      (recEnc (recOf x) ++ List.replicate (framePad (recEnc (recOf x)).length) (0#8))) := by
  simpa only [WalEnc.frame, walRecEnc, List.append_assoc] using h

theorem go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proofGNE
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_CrcWrite : go_etcd_io.etcd.pkg.v3.crc.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum32 : go_etcd_io.etcd.pkg.v3.crc.digest.Sum32.spec (GF := GF) (hG := hG))
    (wp_Size : proto.SizePb.spec (GF := GF) (hG := hG))
    (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (wp_MarshalAppend : proto.MarshalAppendCachedRecord.spec (GF := GF) (hG := hG))
    (wp_pad : go_etcd_io.etcd.server.v3.storage.wal.prepareDataWithPadding.spec (GF := GF) (hG := hG))
    (wp_write : go_etcd_io.etcd.server.v3.storage.wal.write.specNE (GF := GF) (hG := hG))
    (wp_RSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_RIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_RIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_RUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_RClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG) := by
  intro e wi W B ok out pend c rp t d hsz hpc hok
  iintro #Hw
  wp_start as ⟨#Henv, He, Hout, Hr⟩
  iunfold encRecIn at Hr
  icases Hr with ⟨%v, Hv, #Ht, #Hd, %Huf⟩
  ihave ⟨Hv, %Hrp⟩ := typedPointsto_not_null_dup _ _ _ $$ Hv
  iStructNamed Hv
  iunfold ownEncoder at He
  icases He with ⟨%pw, %h, %b, %u, %bs, %us, #Hmu, Hbw, Hpw, Hcrc, Hdig, Hbuf, Hbs, %Hb, Hu64, Hus,
    %Hus⟩
  ihave %Htnn := typedPointsto_not_null _ _ _ $$ Ht
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_if_destruct
  · exact absurd Hif Htnn
  iunfold encEnv at Henv
  icases Henv with ⟨#Hproto, #Hbin, #Hsync, #Htime, #Hmet⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [] as ⟨Hown, -⟩
  · iexact Hmu
  try wp_auto
  iunfold ownDecCrc at Hdig
  icases Hdig with ⟨%l, %tab, %Hh, Hl, #Htab, #Hc32⟩
  subst Hh
  ihave #Hdd := recBytes_recOf _ _ _ _ $$ Hd
  try wp_auto
  wp_apply (wp_CrcWrite l c tab v.Data' d DFrac.discard) $$ [Hl] as ⟨Hl, -⟩
  · iframe; iframe #
  try wp_auto
  wp_apply (wp_Sum32 l (hash.crc32.crc32c c d) tab (DFrac.own 1)) $$ [Hl] as Hl
  · iexact Hl
  try wp_auto
  -- freeze the record: `recRoC rp (recOf ⟨t, c', d⟩)`
  ipersist «$r0»
  ipersist Type'
  ipersist Crc
  ipersist Data
  ipersist unknownFields
  imod recCacheInv_alloc rp [] v.state' v.sizeCache' ⊤ $$ state sizeCache with #Hinv
  ihave #Hnil := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
  ihave #Hro : recRoC rp (recOf ⟨t, hash.crc32.crc32c c d, d⟩) $$ []
  · iunfold recRoC
    iunfold recPtsCC
    iexists v.Type', «$r0_ptr», v.Data'
    have hdata : (recOf ⟨t, hash.crc32.crc32c c d, d⟩).data = (recOf ⟨t, 0#32, d⟩).data := rfl
    rw [hdata]
    simp only [recOf, recCell, recHidden]
    isplitr
    · ipureintro; exact Hrp
    iframe #
    rw [← Huf]
    iframe #
    ipureintro
    exact ufWire_nil _
  try wp_auto
  have wpS := wp_Size pbRecordC (pbRecordC_codecOk wp_RSize wp_RAppend wp_RIsInit wp_RIsNil wp_RUnmarshal wp_RClone) rp (recOf ⟨t, hash.crc32.crc32c c d, d⟩)
  simp only [pbRecordC_ty, pbRecordC_roC, pbRecordC_size] at wpS
  wp_apply wpS $$ [] as %n %hn
  · iframe #
  try wp_auto
  have hS : sint.Z n = recSize (recOf ⟨t, hash.crc32.crc32c c d, d⟩) := hn (by omega)
  have hlenE : (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length < 2 ^ 47 := by
    rw [recEnc_length]; exact hsz
  wp_if_destruct
  · -- larger than the buffer: `proto.Marshal`
    have wpM := wp_Marshal pbRecordC (pbRecordC_codecOk wp_RSize wp_RAppend wp_RIsInit wp_RIsNil wp_RUnmarshal wp_RClone) rp (recOf ⟨t, hash.crc32.crc32c c d, d⟩)
      trivial (by simp only [pbRecordC_size]; omega)
    simp only [pbRecordC_ty, pbRecordC_roC, pbEncC_pbRecordC] at wpM
    wp_apply wpM $$ [] as %dat ⟨Hdat, Hcap, -⟩
    · iframe #
    try wp_auto
    wp_apply (wp_pad dat (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)) (by omega))
      $$ [Hdat Hcap] as %dat2 ⟨Hdat2, Hcap2, -⟩
    · iframe
    rw [← efs_fst_eq]
    generalize hL : (encodeFrameSize (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length).1 = L
    try wp_auto
    wp_apply (wp_write pw wi W B ok out pend u us dat2
      (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩) ++ List.replicate
        (framePad (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length) (0#8)) (DFrac.own 1)
      L Hus
      (by have := framePad_lt (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length
          simp only [List.length_append, List.length_replicate]; omega)
      hpc (by rw [← hL]; exact enc_ok_frame out pend _ hok))
      $$ [Hw] [Hpw Hout Hus Hdat2] as %err ⟨%pend', Hpw, Hus, Hdat2, Hres⟩
    · iexact Hw
    · iframe
      iunfold encEnv
      iframe #
    subst hL
    try wp_auto
    wp_apply wp_Unlock $$ [Hown]
    · iframe
      isplitl []
      · iexact Hmu
      inext; itrivial
    try wp_auto
    iapply HΦ
    iexists pend'
    iframe Hro
    isplitl [Hpw Hbw Hcrc Hl Hbuf Hbs Hu64 Hus]
    · iunfold ownEncoder
      iexists pw, _, b, u, bs, _
      iframe
      iframe Hmu
      isplitl [Hl]
      · iunfold ownDecCrc
        iexists l, tab
        iframe
        iframe Htab Hc32
        ipureintro; rfl
      ipureintro
      exact ⟨Hb, u64Le_length _⟩
    icases Hres with (⟨%ys, %Hr, Hout⟩ | ⟨%a, %b2, %Hr, Hbad⟩)
    · ileft
      iexists ys
      iframe Hout
      ipureintro
      simp only [WalEnc.frame, walRecEnc, WalEnc.encodeFrameSize, List.append_assoc] at Hr ⊢
      exact Hr
    · iright
      iexists a, b2
      iframe Hbad
      ipureintro
      simp only [WalEnc.frame, walRecEnc, WalEnc.encodeFrameSize, List.append_assoc] at Hr ⊢
      exact Hr
  · -- `MarshalAppend` into `e.buf[:0]`
    try wp_auto
    obtain ⟨hbl, hbc⟩ := Hb
    have h0 : sint.Z (W64 0) = 0 := rfl
    have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z b.cap := by
      rw [h0, hbc, hbl]; unfold encBufBytes; omega
    simp only [hsl, _root_.and_self, ite_true]
    ihave Hbc : ownSliceCap w8 b (DFrac.own 1) $$ []
    · iapply ownSliceCap_empty b hbc.symm (by rw [hbl]; unfold encBufBytes; omega)
    icases ownSlice_slice_with_cap (W64 0) (W64 0) b bs ⟨by rw [h0]; exact Int.le_refl 0,
      by rw [h0]; exact Int.le_refl 0, by rw [h0, hbl]; unfold encBufBytes; omega⟩ $$ [Hbs Hbc] with ⟨-, Hb0, Hc0⟩
    · iframe
    have wpA := wp_MarshalAppend opts_ptr (DFrac.own 1) rp
      (recOf ⟨t, hash.crc32.crc32c c d, d⟩) (slice.slice b w8 (W64 0) (W64 0))
      (subslice (sint.nat (W64 0)) (sint.nat (W64 0)) bs) trivial
      (by simp only [pbRecordC_size, subslice, sint.nat, h0]; simp; omega)
    simp only [pbRecordC_ty, pbRecordC_roC, pbEncC_pbRecordC] at wpA
    try wp_auto
    wp_apply wpA $$ [opts Hb0 Hc0] as %b' ⟨Hopts, Hb', Hc', Hor⟩
    · iframe
      iframe #
    have hsub : subslice 0 0 bs = [] := by simp [subslice]
    rw [hsub, List.nil_append]
    try wp_auto
    wp_apply (wp_pad b' (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)) (by omega))
      $$ [Hb' Hc'] as %dat2 ⟨Hdat2, Hcap2, Hback⟩
    · iframe
    rw [← efs_fst_eq]
    generalize hL : (encodeFrameSize (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length).1 = L
    try wp_auto
    wp_apply (wp_write pw wi W B ok out pend u us dat2
      (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩) ++ List.replicate
        (framePad (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length) (0#8)) (DFrac.own 1)
      L Hus
      (by have := framePad_lt (recEnc (recOf ⟨t, hash.crc32.crc32c c d, d⟩)).length
          simp only [List.length_append, List.length_replicate]; omega)
      hpc (by rw [← hL]; exact enc_ok_frame out pend _ hok))
      $$ [Hw] [Hpw Hout Hus Hdat2] as %err ⟨%pend', Hpw, Hus, Hdat2, Hres⟩
    · iexact Hw
    · iframe
      iunfold encEnv
      iframe #
    subst hL
    try wp_auto
    wp_apply wp_Unlock $$ [Hown]
    · iframe
      isplitl []
      · iexact Hmu
      inext; itrivial
    try wp_auto
    ihave ⟨Hb', Hc'⟩ := Hback $$ [Hdat2 Hcap2]
    · iframe
    ihave Hbs' : (∃ bs' : List w8, b ↦* bs') $$ [Hb' Hc' Hor]
    · icases Hor with (%Hpc | ⟨%ys0, Hy, Hyc⟩)
      · ihave %Hwf := ownSliceCap_wf _ _ $$ Hc'
        iapply (encBuf_back b' b _
          (by rw [Hpc.1]; exact sliceIndexRef_w8_zero b)
          (by rw [Hpc.2]; exact w64_sub_W64_zero _) hbc Hwf)
        iframe
      · ihave %Hwf := ownSliceCap_wf _ _ $$ Hyc
        iapply (encBuf_back (slice.slice b w8 (W64 0) (W64 0)) b ys0
          (slice_w8_zero_ptr b _) (slice_w8_zero_cap b _) hbc Hwf)
        iframe
    icases Hbs' with ⟨%bs', Hbs'⟩
    iapply HΦ
    iexists pend'
    iframe Hro
    isplitl [Hpw Hbw Hcrc Hl Hbuf Hbs' Hu64 Hus]
    · iunfold ownEncoder
      iexists pw, _, b, u, bs', _
      iframe
      iframe Hmu
      isplitl [Hl]
      · iunfold ownDecCrc
        iexists l, tab
        iframe
        iframe Htab Hc32
        ipureintro; rfl
      ipureintro
      exact ⟨⟨hbl, hbc⟩, u64Le_length _⟩
    icases Hres with (⟨%ys, %Hr, Hout⟩ | ⟨%a, %b2, %Hr, Hbad⟩)
    · ileft
      iexists ys
      iframe Hout
      ipureintro
      simp only [WalEnc.frame, walRecEnc, WalEnc.encodeFrameSize, List.append_assoc] at Hr ⊢
      exact Hr
    · iright
      iexists a, b2
      iframe Hbad
      ipureintro
      simp only [WalEnc.frame, walRecEnc, WalEnc.encodeFrameSize, List.append_assoc] at Hr ⊢
      exact Hr

/-- `encode.specG`: `specGNE`'s instance (`io.writerStreamP_NE`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proofG
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_CrcWrite : go_etcd_io.etcd.pkg.v3.crc.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum32 : go_etcd_io.etcd.pkg.v3.crc.digest.Sum32.spec (GF := GF) (hG := hG))
    (wp_Size : proto.SizePb.spec (GF := GF) (hG := hG))
    (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (wp_MarshalAppend : proto.MarshalAppendCachedRecord.spec (GF := GF) (hG := hG))
    (wp_pad : go_etcd_io.etcd.server.v3.storage.wal.prepareDataWithPadding.spec (GF := GF) (hG := hG))
    (wp_write : go_etcd_io.etcd.server.v3.storage.wal.write.specNE (GF := GF) (hG := hG))
    (wp_RSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_RIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_RIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_RUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_RClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specG (GF := GF) (hG := hG) := by
  intro e wi W B ok out pend c rp t d hsz hpc hok
  iintro #Hw
  iapply (go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proofGNE wp_Lock wp_Unlock
    wp_CrcWrite wp_Sum32 wp_Size wp_Marshal wp_MarshalAppend wp_pad wp_write
    wp_RSize wp_RAppend wp_RIsInit wp_RIsNil wp_RUnmarshal wp_RClone
    e wi W B ok out pend c rp t d hsz hpc hok)
  iapply io.writerStreamP_NE
  iexact Hw

/-- `encode` over a length-bounded stream: `specG`'s instance (`io.writerStream_P`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_CrcWrite : go_etcd_io.etcd.pkg.v3.crc.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum32 : go_etcd_io.etcd.pkg.v3.crc.digest.Sum32.spec (GF := GF) (hG := hG))
    (wp_Size : proto.SizePb.spec (GF := GF) (hG := hG))
    (wp_Marshal : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (wp_MarshalAppend : proto.MarshalAppendCachedRecord.spec (GF := GF) (hG := hG))
    (wp_pad : go_etcd_io.etcd.server.v3.storage.wal.prepareDataWithPadding.spec (GF := GF) (hG := hG))
    (wp_write : go_etcd_io.etcd.server.v3.storage.wal.write.specNE (GF := GF) (hG := hG))
    (wp_RSize : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_RAppend : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_RIsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_RIsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_RUnmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_RClone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.spec (GF := GF) (hG := hG) := by
  intro e wi W B lim out pend c rp t d hsz hlim
  iintro #Hw
  iapply (go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proofG wp_Lock wp_Unlock
    wp_CrcWrite wp_Sum32 wp_Size wp_Marshal wp_MarshalAppend wp_pad wp_write
    wp_RSize wp_RAppend wp_RIsInit wp_RIsNil wp_RUnmarshal wp_RClone
    e wi W B (fun ys => ys.length ≤ lim) out pend c rp t d hsz
    (fun xs ys h hy => Nat.le_trans (List.IsPrefix.length_le h) hy)
    (by simp only [List.length_append]; exact hlim))
  iapply (io.writerStream_P wi lim W B).1
  iexact Hw

end proof

end EtcdGrove
end Perennial
