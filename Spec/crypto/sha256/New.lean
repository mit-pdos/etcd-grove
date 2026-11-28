/-
`sha256.New()` (`crypto/sha256`, names only here; go1.27.3 `sha256.go`): a fresh SHA-256 `hash.Hash`
(`hashOwn`, exclusive) whose `Write` reads its argument and whose `Sum(nil)` returns a fresh slice
(`hashOk`). A trust-boundary axiom (`Proof/crypto/sha256/New.lean`; pr-nocrash/etcd-22953: rafthttp's
snapshot digest). Lean-first.
-/
module

public import Proof.crypto.sha256.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The SHA-256 hash state `hi`** (exclusive, opaque): the right to `Write` to it and `Sum` it. -/
opaque sha256.hashOwn (hi : GoInterfaceOk) : IProp GF

/-- **`hi`'s `Write` and `Sum` methods** (persistent): `hi.Write(s)` reads `s` (any fraction, kept)
and returns; `hi.Sum(nil)` returns a fresh slice of some bytes. -/
def sha256.hashOk (hi : GoInterfaceOk) : IProp GF :=
  iprop((□ ∀ (s : GoSlice) (dq : DFrac) (xs : List w8),
      {{ sha256.hashOwn hi ∗ s ↦*{dq} xs }}
        (App (Val #(methods hi.ty go!"Write" hi.v)) (Val #s))
      {{ (n : w64) (err : GoInterface), RET (PairV #n #err); sha256.hashOwn hi ∗ s ↦*{dq} xs }}) ∗
    (□ {{ sha256.hashOwn hi }}
        (App (Val #(methods hi.ty go!"Sum" hi.v)) (Val #slice.nil))
      {{ (s : GoSlice), RET #s; sha256.hashOwn hi ∗ ∃ bs : List w8, s ↦* bs }}))

instance sha256.hashOk_persistent (hi : GoInterfaceOk) : Persistent (sha256.hashOk (GF := GF) hi) := by
  unfold sha256.hashOk; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `sha256.New()`: a fresh hash state. -/
abbrev sha256.New.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
    (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
  {{ (h : GoInterface), RET #h; ∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗
      sha256.hashOwn hi ∗ sha256.hashOk hi }}

end spec

end EtcdGrove
end Perennial
