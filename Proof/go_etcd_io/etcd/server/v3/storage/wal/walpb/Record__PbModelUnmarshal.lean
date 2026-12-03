/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Record__PbModelUnmarshal.lean`: the
record reset to `Record{}` is the empty record being decoded (`recDecSt l recEmpty`); `PbModelDecode`
with the recursion limit 10000 then decodes `bs` into it (`recDecodeInto recEmpty bs = recDecodeC bs`),
and the decoded record is frozen into the decoded object (`recDecSt_freeze`, its unknown fields
`ufWire` by `recDecodeC_uf`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.wp_proof
    (wp_Decode :
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelDecode.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst : recDecSt (GF := GF) l recEmpty $$ [Hl]
  · unfold recDecSt
    iexists _
    iframe Hl
    simp only [recEmpty, recCellOwn, recBytesOwn]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l recEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : recDecodeInto recEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show recDecodeC bs = none from hd]
    simp only
    iframe Hb
    iexists e
    iframe He
    ipureintro
    rfl
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire recSchema c'.uf := recDecodeC_uf hd
    imod (recDecSt_freeze l c' huf) $$ Hst with Hown
    wp_auto
    iapply HΦ
    rw [show recDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
