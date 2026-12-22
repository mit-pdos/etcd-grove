/-
**The health handlers' vocabulary** (`server/etcdserver/api/etcdhttp/health.go`; #102 item 9, 2026-12-22): what a
registered check, a health function and the address's protocol are for the handlers, over a fact of the caller's
choice for each outcome. Definitions and proved lemmas only. Lean-first.
* `healthNameOk k`: a check's name (or a registry's type) made of lower-case letters and underscores.
* `healthCheckOk Rs V f`: the check `f`, borrowing `Rs`, whose outcome `b` gives the fact `V b`.
* `healthRegOk Rs V reg ct m`: a registry of checks, all registered.
* `healthAll V S b`: the outcome of the checks `S` together.
* `healthVerdict G st`: the outcome a `HealthStatus`'s `Status` says.
* `healthFnOk`, `healthHfuncOk`: the functions `newHealthHandler` and `NewHealthHandler` take.
* `healthProtoOk P p G`: the protocol `P` admits a health handler's answers at the path `p`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.MuxLemmas
public import Proof.net.http.ReqContextInterimCore
public import Proof.path.Segs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.unicode.utf8.Valid

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std Iris.ProofMode

/-- **A check's name, or a registry's type** (`data_corruption`, `livez`): not empty, of lower-case letters and
underscores (so one path segment, and a valid label value). -/
def etcdhttp.healthNameOk (k : GoString) : Prop :=
  k ≠ [] ∧ k.length < 1048576 ∧ ∀ c ∈ k, (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ c.toNat = 95

instance : DecidablePred etcdhttp.healthNameOk := fun k => by unfold etcdhttp.healthNameOk; infer_instance

theorem etcdhttp.healthNameOk.utf8 {k : GoString} (h : etcdhttp.healthNameOk k) : utf8Valid k :=
  utf8Valid_of_ascii k (fun c hc => by have := h.2.2 c hc; omega)

theorem etcdhttp.healthNameOk.plain {k : GoString} (h : etcdhttp.healthNameOk k) : path.plainSeg k :=
  ⟨h.1, fun c hc => ⟨by rintro rfl; have := h.2.2 _ hc; revert this; decide,
    by rintro rfl; have := h.2.2 _ hc; revert this; decide⟩⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A registered check `f`** (persistent): called on a request's context (`http.srvReqCtxOk`), any number of times,
borrowing `Rs` each time, it returns `nil` with the persistent fact `V true`, or an error whose `Error()` returns
with `V false`. `Rs` is all a check has of the server: a check that reads the store relies on the backend never
being closed while requests are served, and the resource that says so must be in its `Rs` (or in `f`'s contract). -/
def etcdhttp.healthCheckOk (Rs : IProp GF) (V : Bool → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (Φ : val → IProp GF), http.srvReqCtxOk ctx -∗ Rs -∗
    (∀ err : GoInterface, Rs -∗ ((⌜err = GoInterface.nil⌝ ∗ □ V true) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗ □ V false)) -∗ Φ #err) -∗
    WP (App (Val #f) (Val #(GoInterface.ok ctx))) {{ Φ }})

instance etcdhttp.healthCheckOk_persistent (Rs : IProp GF) (V : Bool → IProp GF) (f : GoFunc) :
    Persistent (etcdhttp.healthCheckOk Rs V f) := by
  unfold etcdhttp.healthCheckOk; infer_instance

/-- **The registry `reg` of type `ct`, its checks `m` all registered** (persistent: `HandleHealth` registers every
check before a handler runs, and nothing after): its fields and its map read-only, its type and its checks' names
plain (`healthNameOk`), and each check `k` with its contract, borrowing `Rs`, of the outcome facts `V k`. -/
def etcdhttp.healthRegOk (Rs : IProp GF) (V : GoString → Bool → IProp GF) (reg : Loc) (ct : GoString)
    (m : GMap GoString GoFunc) : IProp GF :=
  iprop(∃ mp : Loc, structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checkType" reg ↦□ ct ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checks" reg ↦□ mp ∗ mp ↦${DFrac.discard} m ∗
    ⌜etcdhttp.healthNameOk ct ∧ ∀ k, (m !! k).isSome → etcdhttp.healthNameOk k⌝ ∗
    □ ∀ (k : GoString) (f : GoFunc), ⌜(m !! k) = some f⌝ -∗ etcdhttp.healthCheckOk Rs (V k) f)

instance etcdhttp.healthRegOk_persistent (Rs : IProp GF) (V : GoString → Bool → IProp GF) (reg : Loc)
    (ct : GoString) (m : GMap GoString GoFunc) : Persistent (etcdhttp.healthRegOk Rs V reg ct m) := by
  unfold etcdhttp.healthRegOk; infer_instance

/-- **The outcome of the checks `S` together**: every one succeeded, or some one failed. -/
def etcdhttp.healthAll (V : GoString → Bool → IProp GF) (S : GoString → Prop) (b : Bool) : IProp GF :=
  if b then iprop(□ ∀ k, ⌜S k⌝ -∗ V k true) else iprop(∃ k, ⌜S k⌝ ∗ □ V k false)

/-- **What a `HealthStatus`'s `Status` says**, of the outcome facts `G`: `"success"` that `G true`, `"error"` that
`G false`; it is one of the two. -/
def etcdhttp.healthVerdict (G : Bool → IProp GF) (st : GoString) : IProp GF :=
  iprop((⌜st = go!"success"⌝ ∗ □ G true) ∨ (⌜st = go!"error"⌝ ∗ □ G false))

instance etcdhttp.healthVerdict_persistent (G : Bool → IProp GF) (st : GoString) :
    Persistent (etcdhttp.healthVerdict G st) := by
  unfold etcdhttp.healthVerdict; infer_instance

/-- **A function `newHealthHandler` takes** (persistent; `runHealthChecks` of a registry's checks): of a request the
server handed a handler, borrowing `Rs`, it returns a `HealthStatus` with its verdict on `G`. As `healthCheckOk`,
what it needs of the server (that the backend is never closed) is in `Rs`. -/
def etcdhttp.healthFnOk (Rs : IProp GF) (G : Bool → IProp GF) (hf : GoFunc) : IProp GF :=
  iprop(□ ∀ (r : Loc) (R : http.HReq) (rd : GoInterface) (Φ : val → IProp GF), http.reqAt r R rd -∗ Rs -∗
    (∀ h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthStatus, Rs -∗
      etcdhttp.healthVerdict G h.Status' -∗ Φ #h) -∗
    WP (App (Val #hf) (Val #r)) {{ Φ }})

instance etcdhttp.healthFnOk_persistent (Rs : IProp GF) (G : Bool → IProp GF) (hf : GoFunc) :
    Persistent (etcdhttp.healthFnOk Rs G hf) := by
  unfold etcdhttp.healthFnOk; infer_instance

/-- **A function `NewHealthHandler` takes** (persistent; `HandleHealth`'s and the gRPC proxy's): on a request's
context, an empty set of excluded alarms, its own, and not serializable (a request has no query, `http.reqAt`),
borrowing `Rs`, it returns a `Health` that is `"true"` only with `G true`, and otherwise gives `G false`. As
`healthCheckOk`, what it needs of the server (that the backend is never closed) is in `Rs`. -/
def etcdhttp.healthHfuncOk (Rs : IProp GF) (G : Bool → IProp GF) (hf : GoFunc) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (ex : Loc) (Φ : val → IProp GF), http.srvReqCtxOk ctx -∗
    ex ↦$ (∅ : GMap GoString Unit) -∗ Rs -∗
    (∀ h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health, Rs -∗
      ((⌜h.Health' = go!"true"⌝ ∗ □ G true) ∨ (⌜h.Health' ≠ go!"true"⌝ ∗ □ G false)) -∗ Φ #h) -∗
    WP (App (App (App (Val #hf) (Val #(GoInterface.ok ctx))) (Val #ex)) (Val #false)) {{ Φ }})

instance etcdhttp.healthHfuncOk_persistent (Rs : IProp GF) (G : Bool → IProp GF) (hf : GoFunc) :
    Persistent (etcdhttp.healthHfuncOk Rs G hf) := by
  unfold etcdhttp.healthHfuncOk; infer_instance

/-- **The protocol `P` admits a health handler's answers at the path `p`**: `405` (not a `GET`) and, only with
the outcome's fact, `200` (`G true`: the reply carries the checks' success) and `503` (`G false`), each of any body;
and any of the headers the handlers set. -/
def etcdhttp.healthProtoOk (P : http.Proto GF) (p : GoString) (G : Bool → IProp GF) : Prop :=
  ∀ (R : http.HReq), R.path = p →
    (∀ γk w, (⊢ P.resp R γk (W64 405) w) ∧ (□ G true ⊢ P.resp R γk (W64 200) w) ∧
      (□ G false ⊢ P.resp R γk (W64 503) w)) ∧
    ∀ hs : List (GoString × GoString),
      (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"Content-Type", go!"X-Content-Type-Options"]) → P.rhdr R hs

/-- **A request the mux routes to an exact pattern** (no trailing `/`) is to it. -/
theorem etcdhttp.path_of_muxRoute (pats : List GoString) (pat : GoString) (R : http.HReq)
    (hl : pat.getLast? ≠ some (W8 47)) (h : http.muxRoute pats R = some pat) : R.path = pat := by
  have hm := route_matches pats R.path pat (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

end defs

end EtcdGrove
end Perennial
