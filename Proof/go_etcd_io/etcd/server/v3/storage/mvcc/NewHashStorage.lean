/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/mvcc/NewHashStorage.lean`. Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewHashStorage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.NewHashStorage.wp_proof : mvcc.NewHashStorage.spec (GF := GF) (hG := hG) := by
  intro lg s
  wp_start as #Hlg
  (try wp_auto)
  wp_alloc h as Hh
  iStructNamed Hh
  ipersist lg
  ipersist store
  -- `hashMu`, over the empty `hashes`; its reader slots pooled at level 0 under the thread bound
  -- (`HashByRev` borrows them), else dropped
  (try wp_auto)
  iapply HΦ
  iframe store
  iintro %a
  ihave HP : ▷ mvcc.hashesR (GF := GF) h a 1 $$ [hashes]
  · inext
    iunfold mvcc.hashesR
    iexists slice.nil, []
    iframe hashes
    isplitr
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    isplitr
    · iapply mvcc.api.hashCache_empty
    · ipureintro; simp
  by_cases Hb : threadBound GF ≤ 2 ^ 30
  · imod (sync.init_RWMutex_threadPoolL (mvcc.hashesR (GF := GF) h a) (E := ⊤) mvcc.hashPoolN 0
        (structFieldRef hashStorage go!"hashMu" h) Hb) $$ HP hashMu with ⟨%γp, #Hg, #Hpool⟩
    imodintro
    unfold mvcc.hashStorageOk
    iexists lg
    iframe lg Hg Hlg
    iintro %_
    iexists γp
    iexact Hpool
  · imod (sync.init_RWMutex (mvcc.hashesR (GF := GF) h a) (E := ⊤)
        (structFieldRef hashStorage go!"hashMu" h)) $$ HP hashMu with Hslots
    icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨-, #Hg⟩
    imodintro
    unfold mvcc.hashStorageOk
    iexists lg
    iframe lg Hg Hlg
    iintro %Hb'
    exact absurd Hb' Hb

end proof

end EtcdGrove
end Perennial
