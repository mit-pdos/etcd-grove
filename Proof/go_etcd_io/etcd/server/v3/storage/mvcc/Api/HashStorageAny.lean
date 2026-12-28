/- **`HashStorage()`'s answer contract at any store handle** (#99, helper "http", 2026-12-19): a `KV` that
serves a store (`isMvcc kv γ`) is a plain store or a watchable store (`isMvcc`'s two cases), so its
`HashStorage()` meets `KV.HashStorage.answer` at its type, from the two receivers' contracts
(`store.HashStorage.answer`, `watchableStore.HashStorage.answer`, proved in `HashStorage.lean`). What the peer
handler `/members/hashkv` (`hashKVHandler.ServeHTTP`) calls on the server's `KV()`, whose type it does not know.
Untrusted: a proved law. Lean-first. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A store handle is an `interface.mkOk` whose `HashStorage()` meets the answer contract at its type** (see the
file header). Not through `shapes.law`, whose other rows need the clock and `reflect`. -/
theorem KV.HashStorage.answer_of_isMvcc (hs : store.HashStorage.answer (GF := GF) (hG := hG))
    (hw : watchableStore.HashStorage.answer (GF := GF) (hG := hG)) (kv : GoInterface) (γ : MvccName) :
    isMvcc (GF := GF) kv γ ⊢
      ⌜∃ (ty : go.GoType) (v : val), kv = interface.mkOk ty v ∧ KV.HashStorage.answer (GF := GF) ty v⌝ := by
  iintro Hmv
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, -⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s, %Hk, -⟩
    ipureintro
    exact ⟨_, _, Hk, hs s⟩
  · iunfold isMvccWatchable at Hmv
    icases Hmv with ⟨%s, %st, %γw, %Hk, -⟩
    ipureintro
    exact ⟨_, _, Hk.1, hw s⟩

/-- The same for the plain contract, which is linked under no thread bound. -/
theorem KV.HashStorage.contract_of_isMvcc (hs : store.HashStorage.spec (GF := GF) (hG := hG))
    (hw : watchableStore.HashStorage.spec (GF := GF) (hG := hG)) (kv : GoInterface) (γ : MvccName) :
    isMvcc (GF := GF) kv γ ⊢
      ⌜∃ (ty : go.GoType) (v : val), kv = interface.mkOk ty v ∧ KV.HashStorage.contract (GF := GF) ty v⌝ := by
  iintro Hmv
  iunfold isMvcc at Hmv
  icases Hmv with #(⟨Hmv, -⟩ | Hmv)
  · iunfold isMvccPlain at Hmv
    icases Hmv with ⟨%s, %Hk, -⟩
    ipureintro
    exact ⟨_, _, Hk, hs s⟩
  · iunfold isMvccWatchable at Hmv
    icases Hmv with ⟨%s, %st, %γw, %Hk, -⟩
    ipureintro
    exact ⟨_, _, Hk.1, hw s⟩

end Perennial.EtcdGrove.mvcc.api
end
