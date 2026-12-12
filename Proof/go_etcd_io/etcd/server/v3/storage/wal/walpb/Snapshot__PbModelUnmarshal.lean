/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelUnmarshal.lean`: the
snapshot reset to `Snapshot{}` is the empty snapshot being decoded (`wsnapDecSt_zero`); `PbModelDecode`
with the recursion limit 10000 then decodes `bs` into it (`wsnapDecodeInto 9999 wsnapEmpty bs =
wsnapDecodeC bs`), and the decoded snapshot is frozen into the decoded object (`wsnapDecSt_freeze`, its
unknown fields `ufWire` by `wsnapDecodeC_uf`, its conf state's by `wsnapDecodeInto_ufOk`); as
`walpb.Record`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelDecode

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

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.wp_proof
    (wp_Decode :
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := wsnapDecSt_zero l $$ Hl
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hbw := ownSlice_wf _ _ _ $$ Hb
  wp_apply (wp_Decode l wsnapEmpty b dq bs (W64 10000) (by
      simp only [wsnapLen, wsnapEmpty, WalSnapC.csC, Option.map_none, Option.getD_none, csLen, csEmpty,
        List.length_nil]
      have := Hbl.1
      rw [show sint.nat b.len = (sint.Z b.len).toNat from rfl] at this
      have : sint.Z b.len < 2 ^ 63 := by word
      omega)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  rw [show uint.nat (W64 10000 - W64 1) = 9999 from rfl] at Hok
  cases hd : wsnapDecodeInto 9999 wsnapEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show wsnapDecodeC bs = none from hd]
    simp only
    iframe Hb
    iexists e
    iframe He
    ipureintro
    rfl
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire walSnapSchema c'.uf := wsnapDecodeC_uf hd
    have hcu : wsnapUfOk c' := wsnapDecodeInto_ufOk hd (by intro w hw; simp [wsnapEmpty] at hw)
    imod (wsnapDecSt_freeze l c' huf hcu) $$ Hst with Hown
    wp_auto
    iapply HΦ
    rw [show wsnapDecodeC bs = some c' from hd]
    simp only
    iframe

/-- **`specOwned`** (2026-12-12, pbfrac): the same proof, the snapshot given back on failure. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.wp_proofOwned
    (wp_Decode :
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.specOwned (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := wsnapDecSt_zero l $$ Hl
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hbw := ownSlice_wf _ _ _ $$ Hb
  wp_apply (wp_Decode l wsnapEmpty b dq bs (W64 10000) (by
      simp only [wsnapLen, wsnapEmpty, WalSnapC.csC, Option.map_none, Option.getD_none, csLen, csEmpty,
        List.length_nil]
      have := Hbl.1
      rw [show sint.nat b.len = (sint.Z b.len).toNat from rfl] at this
      have : sint.Z b.len < 2 ^ 63 := by word
      omega)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  rw [show uint.nat (W64 10000 - W64 1) = 9999 from rfl] at Hok
  cases hd : wsnapDecodeInto 9999 wsnapEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show wsnapDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [Hst]
    · iunfold wsnapDecSt at Hst
      icases Hst with ⟨%v', Hl', -⟩
      iunfold snapStructAny
      iexists v'
      iexact Hl'
    iexists e
    iframe He
    ipureintro
    rfl
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire walSnapSchema c'.uf := wsnapDecodeC_uf hd
    have hcu : wsnapUfOk c' := wsnapDecodeInto_ufOk hd (by intro w hw; simp [wsnapEmpty] at hw)
    imod (wsnapDecSt_freeze l c' huf hcu) $$ Hst with Hown
    wp_auto
    iapply HΦ
    rw [show wsnapDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
