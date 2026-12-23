/- Contract for the standard non-BoringCrypto streaming API.
The three bodies are opaque. A caller must bind the actual function
and method tables to them. The pinned Perennial package currently only
pins Sum256 and package init. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashFactoryLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.Sha256Stream
open Iris Iris.BI Iris.ProofMode backend.SnapshotPipe

variable [GooseExts] [GoGlobalContext]

def receiver : go.GoType := go.GoType.PointerType
  (go.GoType.Named go!"crypto/internal/fips140/sha256.Digest" [])

opaque newImpl [GooseExts] [GoGlobalContext] : val
opaque writeImpl [GooseExts] [GoGlobalContext] : val
opaque sumImpl [GooseExts] [GoGlobalContext] : val

def digest (xs : List w8) : List w8 := (sha256Hash xs).val

omit [GooseExts] [GoGlobalContext] in
theorem digest_length (xs : List w8) : (digest xs).length = 32 :=
  (sha256Hash xs).property

variable [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- Trust-boundary assumption for Go 1.27.3 crypto/sha256.New in the
non-BoringCrypto build. New gives an independent digest. Write appends
the full argument and preserves the caller's bytes. Sum(nil) returns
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
       (□ ∀ ws : List w8,
         {{ state ⟨receiver, #p⟩ ws }}
           (App (Val (λ: "arg1", sumImpl #p "arg1")) (Val #slice.nil))
         {{ (sl : GoSlice), RET #sl; sl ↦* digest ws ∗ state ⟨receiver, #p⟩ ws }}) }}

theorem factory
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false) :
    ∃ state : GoInterfaceOk → List w8 → IProp GF, hashFactory state digest := by
  obtain ⟨state, H⟩ := streaming (GF := GF)
  refine ⟨state, ?_⟩
  unfold hashFactory
  simp only [func_unfold]
  iintro %Φ Hp HΦ
  iapply H $$ Hp
  inext
  iintro %p ⟨Hs, #Hw, #Hu⟩
  iapply HΦ
  iframe Hs
  isplitr
  · ipureintro; exact ⟨hconn, hread⟩
  unfold hashWriteFull hashSum
  simp only [method_unfold]
  iframe Hw Hu

end Perennial.EtcdGrove.Sha256Stream
