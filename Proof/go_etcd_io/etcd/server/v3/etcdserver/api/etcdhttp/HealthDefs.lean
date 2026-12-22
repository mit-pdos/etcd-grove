/-
**The health handlers' vocabulary** (`server/etcdserver/api/etcdhttp/health.go`; #102 item 9, 2026-12-22): what a
registered check, a health function and the address's protocol are for the handlers, over a fact of the caller's
choice for each outcome, which may be about the request (its ticket `γk`: "this member has caught up with what the
client had read before it sent the request" is). Definitions and proved lemmas only. Lean-first.
* `healthNameOk k`: a check's name (or a registry's type) made of lower-case letters and underscores.
* `healthCheckOk Rs V f`: the check `f`, borrowing `Rs`, whose outcome `b` gives the fact `V b`.
* `healthRegOk Rs V reg ct m`: a registry of checks, all registered.
* `healthAll V S b`: the outcome of the checks `S` together.
* `healthVerdict G st`: the outcome a `HealthStatus`'s `Status` says.
* `healthFnOk`, `healthHfuncOk`: the functions `newHealthHandler` and `NewHealthHandler` take.
* `healthProtoOk P p G`: the protocol `P` admits a health handler's answers at the path `p`.
* `healthRoot ct`, `healthSub ct k`: the paths of a registry's endpoints, with their pure facts.
* `healthRegsOk H a Rs hs`: registrations `hs` of a mux, each a handler of what the mux routes to it.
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

/-- A registry's own endpoint: `/livez`, `/readyz`. -/
abbrev etcdhttp.healthRoot (ct : GoString) : GoString := go!"/" ++ ct
/-- One check's endpoint: `/livez/data_corruption`. -/
abbrev etcdhttp.healthSub (ct k : GoString) : GoString := go!"/" ++ ct ++ go!"/" ++ k

theorem etcdhttp.healthNameOk.no {k : GoString} (h : etcdhttp.healthNameOk k) (c : w8)
    (hc : ¬ ((97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ c.toNat = 95)) : c ∉ k := fun hm => hc (h.2.2 c hm)

theorem etcdhttp.healthRoot_lit {ct : GoString} (h : etcdhttp.healthNameOk ct) :
    http.litPathPat (etcdhttp.healthRoot ct) := by
  have h47 := h.no (W8 47) (by decide)
  refine ⟨rfl, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [show (go!"/" : List w8) = [W8 47] from rfl, List.mem_singleton] at hc; subst hc; decide
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h.no _ (by decide) hc)
  · rintro ⟨s, t, e⟩
    have e' : s ++ (W8 47 :: W8 47 :: t) = W8 47 :: ct := by simpa using e
    cases s with
    | nil => simp only [List.nil_append, List.cons.injEq, true_and] at e'; exact h47 (by rw [← e']; simp)
    | cons x s => simp only [List.cons_append, List.cons.injEq] at e'; exact h47 (by rw [← e'.2]; simp)

theorem etcdhttp.healthSub_lit {ct k : GoString} (h : etcdhttp.healthNameOk ct) (hk : etcdhttp.healthNameOk k) :
    http.litPathPat (etcdhttp.healthSub ct k) := by
  have h47 := h.no (W8 47) (by decide)
  have k47 := hk.no (W8 47) (by decide)
  refine ⟨rfl, ?_, ?_⟩
  · intro c hc
    simp only [etcdhttp.healthSub, show (go!"/" : List w8) = [W8 47] from rfl, List.mem_append,
      List.mem_singleton] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · subst hc; decide
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact h.no _ (by decide) hc)
    · subst hc; decide
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk.no _ (by decide) hc)
  · rintro ⟨s, t, e⟩
    have e' : s ++ (W8 47 :: W8 47 :: t) = W8 47 :: (ct ++ (W8 47 :: k)) := by
      simpa [etcdhttp.healthSub] using e
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at e'
      cases ct with
      | nil => exact h.1 rfl
      | cons c ct =>
        simp only [List.cons_append, List.cons.injEq] at e'
        exact h47 (by rw [← e'.1]; simp)
    | cons x s =>
      simp only [List.cons_append, List.cons.injEq] at e'
      rcases List.append_eq_append_iff.1 e'.2 with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
      · cases b with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at h2
          exact k47 (by rw [← h2]; simp)
        | cons y b =>
          simp only [List.cons_append, List.cons.injEq] at h2
          exact h47 (by rw [h1, ← h2.1]; simp)
      · cases b with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at h2
          exact k47 (by rw [h2]; simp)
        | cons y b =>
          simp only [List.cons_append, List.cons.injEq] at h2
          exact k47 (by rw [h2.2]; simp)

/-- A path ending in a plain name has no trailing slash. -/
theorem etcdhttp.healthNameOk.last {k : GoString} (h : etcdhttp.healthNameOk k) (p : GoString) :
    (p ++ k).getLast? ≠ some (W8 47) := by
  intro hl
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h.1, Option.some_or, Option.some.injEq] at hl
  exact h.no (W8 47) (by decide) (hl ▸ List.getLast_mem h.1)

theorem etcdhttp.healthSub_inj {ct k k' : GoString} (h : etcdhttp.healthSub ct k = etcdhttp.healthSub ct k') :
    k = k' := List.append_cancel_left h

theorem etcdhttp.healthSub_ne_root (ct k : GoString) : etcdhttp.healthSub ct k ≠ etcdhttp.healthRoot ct := by
  intro h
  have := congrArg List.length h
  simp only [etcdhttp.healthSub, etcdhttp.healthRoot, List.length_append] at this
  have : (go!"/" : List w8).length = 1 := rfl
  omega

/-- `path.Join` of the registry's path and a check's name is the check's path. -/
theorem etcdhttp.healthSub_join {ct k : GoString} (h : etcdhttp.healthNameOk ct) (hk : etcdhttp.healthNameOk k) :
    path.joinModel [etcdhttp.healthRoot ct, k] = etcdhttp.healthSub ct k := by
  have := path.joinModel_segs [ct] k (by simp) (by intro x hx; rw [List.mem_singleton.1 hx]; exact h.plain) hk.plain
  simpa [path.segsPath, etcdhttp.healthRoot, etcdhttp.healthSub] using this

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.net.http.Assumptions]

/-- **A registered check `f`** (persistent): called on a request's context (`http.srvReqCtxOk`), any number of times,
borrowing `Rs` each time (and with a later credit, for the client's invariants), it returns `nil` with the persistent fact `V true`, or an error `fmt` prints by its `Error()`
with `V false`. The facts are about the request being answered, of the ticket `γk` (`http.Proto.resp`'s), which the code
does not see: the check is proved for any. `Rs` is all a check has of the server: a check that reads the store relies on the backend never
being closed while requests are served, and the resource that says so must be in its `Rs` (or in `f`'s contract). -/
def etcdhttp.healthCheckOk (Rs : IProp GF) (V : GName → Bool → IProp GF) (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (γk : GName) (ctx : GoInterfaceOk) (Φ : val → IProp GF), £ 1 -∗ http.srvReqCtxOk ctx -∗ Rs -∗
    (∀ err : GoInterface, Rs -∗ ((⌜err = GoInterface.nil⌝ ∗ □ V γk true) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗ □ V γk false)) -∗ Φ #err) -∗
    WP (App (Val #f) (Val #(GoInterface.ok ctx))) {{ Φ }})

instance etcdhttp.healthCheckOk_persistent (Rs : IProp GF) (V : GName → Bool → IProp GF) (f : GoFunc) :
    Persistent (etcdhttp.healthCheckOk Rs V f) := by
  unfold etcdhttp.healthCheckOk; infer_instance

/-- **The registry `reg` of type `ct`, its checks `m` all registered** (persistent: `HandleHealth` registers every
check before a handler runs, and nothing after): its fields and its map read-only, its type and its checks' names
plain (`healthNameOk`), and each check `k` with its contract, borrowing `Rs`, of the outcome facts `V γk k`. -/
def etcdhttp.healthRegOk (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (reg : Loc) (ct : GoString)
    (m : GMap GoString GoFunc) : IProp GF :=
  iprop(∃ mp : Loc, structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checkType" reg ↦□ ct ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry go!"checks" reg ↦□ mp ∗ mp ↦${DFrac.discard} m ∗
    ⌜etcdhttp.healthNameOk ct ∧ ∀ k, (m !! k).isSome → etcdhttp.healthNameOk k⌝ ∗
    □ ∀ (k : GoString) (f : GoFunc), ⌜(m !! k) = some f⌝ -∗ etcdhttp.healthCheckOk Rs (fun γk => V γk k) f)

instance etcdhttp.healthRegOk_persistent (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (reg : Loc)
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
server handed a handler, of any ticket `γk`, borrowing `Rs`, it returns a `HealthStatus` with its verdict on `G γk`. As `healthCheckOk`,
what it needs of the server (that the backend is never closed) is in `Rs`. -/
def etcdhttp.healthFnOk (Rs : IProp GF) (G : GName → Bool → IProp GF) (hf : GoFunc) : IProp GF :=
  iprop(□ ∀ (γk : GName) (r : Loc) (R : http.HReq) (rd : GoInterface) (Φ : val → IProp GF), http.reqAt r R rd -∗ Rs -∗
    (∀ h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthStatus, Rs -∗
      etcdhttp.healthVerdict (G γk) h.Status' -∗ Φ #h) -∗
    WP (App (Val #hf) (Val #r)) {{ Φ }})

instance etcdhttp.healthFnOk_persistent (Rs : IProp GF) (G : GName → Bool → IProp GF) (hf : GoFunc) :
    Persistent (etcdhttp.healthFnOk Rs G hf) := by
  unfold etcdhttp.healthFnOk; infer_instance

/-- **A function `NewHealthHandler` takes** (persistent; `HandleHealth`'s and the gRPC proxy's): on a request's
context, of any ticket `γk`, an empty set of excluded alarms, its own, and not serializable (a request has no query, `http.reqAt`),
borrowing `Rs`, it returns a `Health` that is `"true"` only with `G γk true`, and otherwise gives `G γk false`. As
`healthCheckOk`, what it needs of the server (that the backend is never closed) is in `Rs`. -/
def etcdhttp.healthHfuncOk (Rs : IProp GF) (G : GName → Bool → IProp GF) (hf : GoFunc) : IProp GF :=
  iprop(□ ∀ (γk : GName) (ctx : GoInterfaceOk) (ex : Loc) (Φ : val → IProp GF), http.srvReqCtxOk ctx -∗
    ex ↦$ (∅ : GMap GoString Unit) -∗ Rs -∗
    (∀ h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health, Rs -∗
      ((⌜h.Health' = go!"true"⌝ ∗ □ G γk true) ∨ (⌜h.Health' ≠ go!"true"⌝ ∗ □ G γk false)) -∗ Φ #h) -∗
    WP (App (App (App (Val #hf) (Val #(GoInterface.ok ctx))) (Val #ex)) (Val #false)) {{ Φ }})

instance etcdhttp.healthHfuncOk_persistent (Rs : IProp GF) (G : GName → Bool → IProp GF) (hf : GoFunc) :
    Persistent (etcdhttp.healthHfuncOk Rs G hf) := by
  unfold etcdhttp.healthHfuncOk; infer_instance

/-- **The protocol `P` admits a health handler's answers at the path `p`**: `405` (not a `GET`) and, only with
the outcome's fact of the request's ticket, `200` (`G γk true`: the reply carries the checks' success) and `503`
(`G γk false`), each of any body;
and any of the headers the handlers set. -/
def etcdhttp.healthProtoOk (P : http.Proto GF) (p : GoString) (G : GName → Bool → IProp GF) : Prop :=
  ∀ (R : http.HReq), R.path = p →
    (∀ γk w, (⊢ P.resp R γk (W64 405) w) ∧ (□ G γk true ⊢ P.resp R γk (W64 200) w) ∧
      (□ G γk false ⊢ P.resp R γk (W64 503) w)) ∧
    ∀ hs : List (GoString × GoString),
      (∀ kv ∈ hs, kv.1 ∈ [go!"Allow", go!"Content-Type", go!"X-Content-Type-Options"]) → P.rhdr R hs

/-- **`Rs` lends `X` to a request** (persistent): from the per-request resource `Rs` and a later credit, a request gets
`X`, and gives `X` back for `Rs` when it is done. `http.rsLends` with the credit: a thread pool lends its item under a
later (`threadPool.borrowL`), and the call of a `HandlerFunc` takes the steps that pay for it. -/
def etcdhttp.healthLends (Rs X : IProp GF) : IProp GF :=
  iprop(□ (Rs -∗ £ 1 ={⊤}=∗ X ∗ (X ={⊤}=∗ Rs)))

instance etcdhttp.healthLends_persistent (Rs X : IProp GF) : Persistent (etcdhttp.healthLends Rs X) := by
  unfold etcdhttp.healthLends; infer_instance

/-- **A `HandlerFunc` whose function borrows `X`** handles what a mux routes to it from any resource that lends `X`. -/
theorem etcdhttp.handlerFor_HandlerFunc_lends (H : http.HttpNet GF) (a : GoString) (Rs X : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    etcdhttp.healthLends Rs X ∗ http.handlerFnFor H a X pats pat f ⊢
      http.handlerFor H a Rs pats pat (interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) := by
  unfold http.handlerFnFor http.handlerFor etcdhttp.healthLends
  iintro ⟨#HL, #Hf⟩
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  wp_method_call
  wp_auto_lc 1
  iapply fupd_wp
  imod HL $$ HRs Hlc1 with ⟨HX, Hback⟩
  imodintro
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HX]
  · iapply Hf $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HX
  iintro %v ⟨HX, Hd⟩
  iapply fupd_wp
  imod Hback $$ HX with HRs
  imodintro
  cases hp : v.isPanic
  · wp_auto
    iframe HRs
    unfold http.handlerDone
    icases Hd with (Hd | ⟨%hp', -⟩)
    · ileft; iexact Hd
    · rw [hp] at hp'; cases hp'
  · obtain ⟨p, rfl⟩ := val.isPanic_eq_true hp
    wp_auto
    iframe

/-- **The registrations `hs`** of a mux (persistent): each is a handler of what the mux routes to its pattern, under
any pattern list, on the address `a`, each request borrowing `Rs` of whatever lends it (`healthLends`). -/
def etcdhttp.healthRegsOk (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (hs : List (GoString × GoInterface)) : IProp GF :=
  iprop(□ ∀ reg : GoString × GoInterface, ⌜reg ∈ hs⌝ → ∀ (Rs' : IProp GF) (pats : List GoString),
    etcdhttp.healthLends Rs' Rs -∗ http.handlerFor H a Rs' pats reg.1 reg.2)

instance etcdhttp.healthRegsOk_persistent (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (hs : List (GoString × GoInterface)) : Persistent (etcdhttp.healthRegsOk H a Rs hs) := by
  unfold etcdhttp.healthRegsOk; infer_instance

theorem etcdhttp.healthRegsOk_one (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pat : GoString) (f : GoFunc) :
    (□ ∀ pats : List GoString, http.handlerFnFor H a Rs pats pat f) ⊢
      etcdhttp.healthRegsOk H a Rs [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)] := by
  unfold etcdhttp.healthRegsOk
  iintro #Hf !> %reg %hreg %Rs' %pats #HL
  rw [List.mem_singleton] at hreg
  subst hreg
  iapply etcdhttp.handlerFor_HandlerFunc_lends H a Rs' Rs
  iframe HL
  iapply Hf

theorem etcdhttp.healthRegsOk_append (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (hs hs' : List (GoString × GoInterface)) :
    etcdhttp.healthRegsOk H a Rs hs ∗ etcdhttp.healthRegsOk H a Rs hs' ⊢ etcdhttp.healthRegsOk H a Rs (hs ++ hs') := by
  unfold etcdhttp.healthRegsOk
  iintro ⟨#H1, #H2⟩ !> %reg %hreg
  rcases List.mem_append.1 hreg with h | h
  · iapply H1; ipureintro; exact h
  · iapply H2; ipureintro; exact h

/-- The verdict on one check, of `healthAll` of it alone. -/
theorem etcdhttp.healthVerdict_one (V : GoString → Bool → IProp GF) (k st : GoString) :
    etcdhttp.healthVerdict (etcdhttp.healthAll V (· ∈ [k])) st ⊢ etcdhttp.healthVerdict (V k) st := by
  unfold etcdhttp.healthVerdict etcdhttp.healthAll
  simp only [↓reduceIte, Bool.false_eq_true]
  iintro H
  icases H with (⟨%h, #H⟩ | ⟨%h, #H⟩)
  · ileft
    isplitr
    · ipureintro; exact h
    imodintro
    iapply H
    ipureintro; exact List.mem_singleton.2 rfl
  · iright
    isplitr
    · ipureintro; exact h
    icases H with ⟨%k', %hk, #H⟩
    rw [List.mem_singleton] at hk
    subst hk
    iexact H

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
