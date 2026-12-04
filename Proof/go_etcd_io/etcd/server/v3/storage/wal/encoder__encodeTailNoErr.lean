/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/encoder__encodeTailNoErr.lean`:
`encoder.encode.specGNE` (a writer called only with bytes) over the tail's writer under coverage
(`wal.tailWriterWS`: a failed write leaves the tail full, `tailWBS`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeTailNoErr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.encoder__encodeTail
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterWS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- See the file header. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.wp_proofTailNoErr
    (Mr : WalMarshal)
    (wp_encode : go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specGNE (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.encoder.encode.specTailNoErr (Sio := Sio) (W := W) Mr := by
  intro hS0 R jr r e f fd name dir γ i H md cuts o0 sz out pend c rp t d hrs hpre hosz hsz
  iintro %Φ ⟨#Harea, #Henv, Henc, HW, Hrec⟩ HΦ
  icases ownEncoder_pend_le e (wal.fileWi f) c pend $$ Henc with ⟨%hpl, Henc⟩
  have hfr := frame_walRecEnc_lt ⟨t, hash.crc32.crc32c c d, d⟩ hrs
  have hok : tailOkW Mr H md cuts o0 (out ++ pend ++ frame (walRecEnc ⟨t, hash.crc32.crc32c c d, d⟩)) := by
    refine ⟨hpre, ?_⟩
    simp only [List.length_append]
    omega
  have hszM : sz ≤ maxBytes := hsz
  ihave #Hwr := wal.tailWriterWS (W := W) hS0 Mr R jr r f fd name dir γ i H md cuts o0 sz hszM $$ Harea
  ihave #Hsp := wp_encode e (wal.fileWi f) (walTailWS (W := W) f fd name dir γ i H md cuts o0 sz)
    (tailWBS (W := W) f fd name dir γ i H md cuts o0) (tailOkW Mr H md cuts o0) out pend c rp t d hrs
    (fun _ _ hp hy => tailOkW_prefix hp hy) hok $$ Hwr
  wp_apply Hsp $$ [Henc HW Hrec] as %err ⟨%pend', Henc, Hro, Hres⟩
  · iframe Henv Henc Hrec
    iunfold walTailWS
    rw [Nat.max_eq_left hosz]
    iframe HW
    ipureintro; exact Nat.le_trans hosz (Nat.le_max_left _ _)
  iapply HΦ
  iexists pend'
  iframe Henc Hro
  icases Hres with (⟨%ys, %hys, HW⟩ | ⟨%a, %b, %hab, HB⟩)
  · ileft
    iunfold walTailWS at HW
    icases HW with ⟨HW, %hb⟩
    iexists (out ++ ys), max sz (o0 + (out ++ ys).length)
    iframe HW
    ipureintro
    refine ⟨hys.1, by rw [List.append_assoc, hys.2, List.append_assoc], Nat.le_max_right _ _, ?_⟩
    have : maxBytes = 0xffffffff000 := rfl
    omega
  · iright
    iunfold tailWBS at HB
    icases HB with ⟨%ys, %hys, HB⟩
    obtain ⟨herr, hpe, hab⟩ := hab
    iexists (out ++ a ++ ys)
    iframe HB
    ipureintro
    have hp1 : out ++ a ++ ys <+: out ++ (pend ++ frame (walRecEnc ⟨t, hash.crc32.crc32c c d, d⟩)) := by
      rw [List.append_assoc]
      exact List.prefix_append_right_inj out |>.2 ((List.prefix_append_right_inj a |>.2 hys.1).trans hab)
    have hl : (a ++ ys).length < (pend ++ frame (walRecEnc ⟨t, hash.crc32.crc32c c d, d⟩)).length := by
      have := hab.length_le
      simp only [List.length_append] at this ⊢
      omega
    refine ⟨herr, hpe, by simpa [List.append_assoc] using hp1, ?_⟩
    simp only [List.length_append] at hl ⊢
    omega

end proof

end EtcdGrove
end Perennial
