/-
Register the endpoints used by the peer prober. A duplicate id leaves the
existing status in place. The caller looks up the live status separately.
-/
module

public import Perennial.Proof.time.Base
public import Proof.encoding.json.Registry
public import Spec.github_com.xiang90.probing.Status
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

local notation "pr" => github_com.xiang90.probing.prober

/-- The peer monitor calls AddHTTP with a four-second period. The new probe
can retain the entire endpoint slice for the lifetime of the target. -/
abbrev probing.prober.AddHTTP.spec : Prop :=
  ∀ (p : Loc) (id : GoString) (endpoints : GoSlice) (ss : List GoString) (rt : GoInterface),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ encoding.json.codecDirect ∗
    (□ ∀ u, ⌜u ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF),
      ⌜u = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) ∗
     structFieldRef pr go!"tr" p ↦□ rt ∗ probing.rtProbeOk rt ∗
     (∃ γ, sync.isMutex γ (structFieldRef pr go!"mu" p) (probing.targets p)) ∗
     endpoints ↦* (ss.map fun x => x ++ go!"/raft/probing") }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.xiang90.probing.prober.ty @!! go!"AddHTTP"))
      (Val #id)) (Val #(W64 4000000000))) (Val #endpoints))
  {{ (e : GoInterface), RET #e; True }}

/-- Find the function bound to the translation's `$go` temporary. Looking
through application and lambda nodes suffices on the path to this spawn. -/
def probing.prober.findWorker : Expr → Option Expr
  | .App (.Rec _ (.BNamed "$go") _) (.Rec .BAnon .BAnon body) => some body
  | .App f e => probing.prober.findWorker f <|> probing.prober.findWorker e
  | .Rec _ _ body => probing.prober.findWorker body
  | _ => none

/-- The generated fork expression, specialized to the four captured stack
locations. The application at `wp_fork` checks it against the code by
definitional equality, including the substitutions. -/
def probing.prober.worker (pp ep sp tp : Loc) : Expr :=
  let raw := match github_com.xiang90.probing.prober.AddHTTP.impl with
    | .RecV _ _ e => probing.prober.findWorker e
    | _ => none
  let body := raw.get (by rfl)
  App (Val (LamV BAnon (subst "ticker" #tp (subst "s" #sp
    (subst "endpoints" #ep (subst "p" #pp body)))))) (Val #())

/-- Only the new goroutine receives the endpoints and the local variables
it captures. The map retains the unique right to stop the probe. -/
abbrev probing.prober.workerSpec : Prop :=
  ∀ (pp ep sp tp p s t tch : Loc) (γt : ChanNames)
    (endpoints : GoSlice) (ss : List GoString) (rt : GoInterface),
  ss ≠ [] → (∀ u ∈ ss, types.plainPeerURL u) →
  isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ encoding.json.codecDirect ∗
    (□ ∀ u, ⌜u ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF),
      ⌜u = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) ∗
    pp ↦ p ∗ ep ↦ endpoints ∗ sp ↦ s ∗ tp ↦ t ∗
    structFieldRef github_com.xiang90.probing.prober go!"tr" p ↦□ rt ∗ probing.rtProbeOk rt ∗
    probing.observed s ∗ time.isTicker t tch γt ∗
    endpoints ↦* (ss.map fun x => x ++ go!"/raft/probing") ⊢
  WP (probing.prober.worker pp ep sp tp) {{ v, ⌜v.isPanic = false⌝ }}

end spec

end EtcdGrove
end Perennial
