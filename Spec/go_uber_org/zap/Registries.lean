/-
The state of zap's two registries, as its package initializer leaves it and nothing in etcd changes it: the encoder
constructors (`encoder.go`, `_encoderNameToConstructor` under `_encoderMutex`) and the sink factories
(`sink.go`, `_sinkRegistry`). `RegisterEncoder` and `RegisterSink`, which would add to them, are not translated.
p2-su-zap, 2026-12-24.
-/
module

public import GeneratedProof.go_uber_org.zap
public import Perennial.Proof.sync
public import Perennial.Proof.ThreadPool
public import Perennial.Proof.sync.RWMutexGuard
public import Proof.net.url.PkgInit
public import Proof.net.url.Defs
public import Proof.net.url.ParseDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- The namespace of the encoder registry's pool of reader slots. -/
def zap.encPoolN : Namespace := nroot.@"zap.encoders"

/-- **The encoder registry** (persistent): `"json"` names a constructor that returns an encoder and no error, and
`_encoderMutex` guards nothing (the map is never written). Its reader slots are a thread pool's: a reader borrows
one with its thread token. -/
def zap.encodersOk : IProp GF :=
  iprop(∃ (mref : Loc) (m : GMap GoString GoFunc) (f : GoFunc),
    typedPointsto (globalAddr zap._encoderNameToConstructor) mref DFrac.discard ∗ mref ↦$□ m ∗
    ⌜m !! go!"json" = some f⌝ ∗
    □ (∀ cfg : zap.zapcore.EncoderConfig, {{ True }} (App (Val #f) (Val #cfg))
        {{ (e : GoInterface), RET (PairV #e #interface.nil); True }}) ∗
    ∃ γ : GName, threadPool.isThreadPool zap.encPoolN γ
        (sync.ownRWMutex (globalAddr zap._encoderMutex) (fun _ => iprop(True))))

instance zap.encodersOk_persistent : Persistent (zap.encodersOk (GF := GF)) := by
  unfold zap.encodersOk; infer_instance

/-- What `sinkRegistry.newSink("stderr")` returns: `nopCloserSink{os.Stderr}`. -/
def zap.stderrSink (s : GoInterfaceOk) : Prop :=
  ∃ f : Loc, GoInterface.ok s = interface.mkOk zap.nopCloserSink.ty
    #(zap.nopCloserSink.mk (interface.mkOk (go.GoType.PointerType _root_.Perennial.os.File.ty) #f))

/-- The URL `url.Parse("stderr")` returns, its scheme set to `"file"` by `newSink`. -/
def zap.stderrURL : _root_.Perennial.net.url.URL :=
  ({ scheme := go!"file", path := go!"stderr" } : _root_.Perennial.net.url.URLRec).val null

/-- **The sink registry** at `sr` (persistent): `"file"` names a factory that maps the URL of `"stderr"` to
`os.Stderr`'s sink; its mutex guards nothing (the map is never written). -/
def zap.sinkRegistryOk (sr : Loc) : IProp GF :=
  iprop(∃ (mref : Loc) (m : GMap GoString GoFunc) (f : GoFunc) (γ : _),
    ⌜sr ≠ null⌝ ∗
    sr.[zap.sinkRegistry, go!"factories"] ↦□ mref ∗ mref ↦$□ m ∗ ⌜m !! go!"file" = some f⌝ ∗
    sync.isMutex γ (sr.[zap.sinkRegistry, go!"mu"]) iprop(True) ∗
    □ (∀ u : Loc, {{ u ↦ zap.stderrURL }} (App (Val #f) (Val #u))
        {{ (s : GoInterfaceOk), RET (PairV #(GoInterface.ok s) #interface.nil); ⌜zap.stderrSink s⌝ }}))

instance zap.sinkRegistryOk_persistent (sr : Loc) : Persistent (zap.sinkRegistryOk (GF := GF) sr) := by
  unfold zap.sinkRegistryOk; infer_instance

/-- `_sinkRegistry` holds a sink registry for good. -/
def zap.sinksOk : IProp GF :=
  iprop(∃ sr : Loc, typedPointsto (globalAddr zap._sinkRegistry) sr DFrac.discard ∗ zap.sinkRegistryOk sr)

instance zap.sinksOk_persistent : Persistent (zap.sinksOk (GF := GF)) := by
  unfold zap.sinksOk; infer_instance

end spec

end EtcdGrove
end Perennial
