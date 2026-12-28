/- Contract for the non-BoringCrypto streaming API. The implementation
names refer to Go bodies translated by Perennial 530e1727a. -/
module
public import Perennial.Proof.crypto.sha256.Base
public import Perennial.Code.crypto.internal.fips140.sha256
public import Perennial.GooseLang.Ext.Sha256.Impl

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Sha256Stream
open Iris Iris.BI

variable [GooseExts] [GoGlobalContext]

abbrev receiver : go.GoType :=
  go.GoType.PointerType _root_.Perennial.crypto.internal.fips140.sha256.Digest.ty

abbrev newImpl : val := _root_.Perennial.crypto.sha256.New.impl
abbrev writeImpl : val := _root_.Perennial.crypto.internal.fips140.sha256.Digest.Write.impl
abbrev sumImpl : val := _root_.Perennial.crypto.internal.fips140.sha256.Digest.Sum.impl

def digest (xs : List w8) : List w8 := (sha256Hash xs).val

omit [GooseExts] [GoGlobalContext] in
theorem digest_length (xs : List w8) : (digest xs).length = 32 :=
  (sha256Hash xs).property

variable [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- Trust-boundary assumption for Go 1.27.3 crypto/sha256.New in the
non-BoringCrypto build. Sum calls RecordApproved. This contract covers
the return of getIndicator and, when unset, setIndicator. Go implements
these runtime calls by reading and updating a per-goroutine indicator.
New gives an independent digest. Write appends
the full argument and preserves the caller's bytes. For fewer than
2^61 accumulated bytes (a 64-bit bit count), Sum(nil) returns
an owned slice and leaves the accumulator available for more writes.
See crypto/sha256/sha256.go and crypto/internal/fips140/sha256/sha256.go
and the Go tests in examples/axiomcx/sha256stream. Only the existing
functional sha256Hash is used. No collision or injectivity claim. -/
axiom streaming :
  ∃ state : GoInterfaceOk → List w8 → IProp GF,
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val newImpl) (Val #()))
    {{ (p : Loc), RET #(GoInterface.ok ⟨receiver, #p⟩);
       state ⟨receiver, #p⟩ [] ∗
       (□ ∀ (sl : GoSlice) (dq : DFrac) (chunk ws : List w8),
         {{ sl ↦*{dq} chunk ∗ state ⟨receiver, #p⟩ ws }}
           (App (Val (λ: "arg1", writeImpl #p "arg1")) (Val #sl))
         {{ RET (PairV #(W64 chunk.length) #GoInterface.nil);
            sl ↦*{dq} chunk ∗ state ⟨receiver, #p⟩ (ws ++ chunk) }}) ∗
       (□ ∀ (ws : List w8) (_ : ws.length < 2 ^ 61),
         {{ state ⟨receiver, #p⟩ ws }}
           (App (Val (λ: "arg1", sumImpl #p "arg1")) (Val #slice.nil))
         {{ (sl : GoSlice), RET #sl; sl ↦* digest ws ∗ state ⟨receiver, #p⟩ ws }}) }}

end Perennial.EtcdGrove.Sha256Stream
