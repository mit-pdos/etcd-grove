/-
**`HandleHealth`'s endpoints over a started member** (`server/etcdserver/api/etcdhttp/health.go`; #102 item 9,
2026-12-22): which answers each one gives, in a deployment with auth off that raises no alarm. Lean-first.
* `healthFreshAt E γr c Fr`: what a completed linearizable read lets the member say of a request (`Fr γk`).
* `healthLin Fr`, `healthSure`: the outcome facts of an endpoint that makes a linearizable read, and of one that
  cannot fail.
* `healthLinPaths`, `healthSurePaths`, `healthAddrOk`: the endpoints of each kind; what an address's protocol must admit.
* `healthSrv`: the server's facts.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.AlarmFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Perennial.GooseLang.NotCrashed

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The endpoints that make a linearizable read: `200` says that a quorum served it during the request. -/
def etcdhttp.healthLinPaths : List GoString := [go!"/health", go!"/readyz", go!"/readyz/linearizable_read"]

/-- `/livez`'s endpoints. -/
def etcdhttp.livezPaths : List GoString := [go!"/livez", go!"/livez/serializable_read"]

/-- `/readyz`'s endpoints. -/
def etcdhttp.readyzPaths : List GoString := [go!"/readyz", go!"/readyz/data_corruption", go!"/readyz/serializable_read",
  go!"/readyz/linearizable_read", go!"/readyz/non_learner"]

/-- The endpoints that never answer `503` (auth off, no alarm, voters only, the backend open). -/
def etcdhttp.healthSurePaths : List GoString := [go!"/livez", go!"/livez/serializable_read",
  go!"/readyz/data_corruption", go!"/readyz/serializable_read", go!"/readyz/non_learner"]

theorem etcdhttp.isSome_insert [GooseExts] (m : GMap GoString GoFunc) (n k : GoString) (c : GoFunc) :
    ((<[n := c]> m) !! k).isSome ↔ k = n ∨ (m !! k).isSome := by
  by_cases e : n = k
  · subst e; rw [GMap.lookup_insert]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · rw [GMap.lookup_insert_ne _ _ e]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd h.symm e) id⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- The outcome facts of a check that makes a linearizable read: success gives `Fr` of the request's ticket, failure
says nothing. -/
def etcdhttp.healthLin (Fr : GName → IProp GF) (γk : GName) (b : Bool) : IProp GF :=
  if b then Fr γk else iprop(True)

/-- The outcome facts of a check that cannot fail; its success says nothing more. -/
def etcdhttp.healthSure (_ : GName) (b : Bool) : IProp GF :=
  if b then iprop(True) else iprop(False)

/-- `/readyz`'s checks' outcome facts. -/
def etcdhttp.readyzFacts (Fr : GName → IProp GF) (γk : GName) (k : GoString) (b : Bool) : IProp GF :=
  if k = go!"linearizable_read" then etcdhttp.healthLin Fr γk b else etcdhttp.healthSure γk b

/-- **What the member may say of a request once a linearizable read served during it completed** (persistent). For any
ticket `γk`, before the read: a client read update `Q` for it to run at its linearization point, and a log `F` its
store is known to have reached; after it, from what it learned (`healthReadOk`), `Fr γk`. Both steps may use the
generation's crash token (`|NC`), the first a later credit, so `Fr` may be a fact that outlives a crash of this member. -/
def etcdhttp.healthFreshAt (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (Fr : GName → IProp GF) : IProp GF :=
  iprop(□ ∀ γk : GName, £ 1 -∗ |NC={⊤}=> ∃ (Q : List EntryModel → IProp GF) (F : mvcc.Log),
    kvDep γr.kv Q ∗ srvApi.kvLogLb E.γs F ∗
    □ (etcdhttp.healthReadOk E γr c F Q false -∗ |NC={⊤}=> □ Fr γk))

instance etcdhttp.healthFreshAt_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (Fr : GName → IProp GF) :
    Persistent (etcdhttp.healthFreshAt E γr c Fr) := by
  unfold etcdhttp.healthFreshAt; infer_instance

/-- **The server `s` the health endpoints check** (persistent): its read views, with auth off (`healthReadSrv`, which
relies on the backend being open while requests are served), no alarm ever raised, its leader's cell, and a cluster of
voters only. -/
def etcdhttp.healthSrv (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) : IProp GF :=
  iprop(etcdhttp.healthReadSrv s E ρ γr ∗ etcdhttp.srvAlarmsP s (· = []) ∗ srvLeadInv s ∗
    ∃ cl : Loc, srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl)

instance etcdhttp.healthSrv_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    Persistent (etcdhttp.healthSrv s E ρ γr) := by
  unfold etcdhttp.healthSrv; infer_instance

/-- **The protocol `P` admits every health endpoint's answers**: `200` of a linearizable one only with `Fr` of the
request's ticket, and `503` only of a linearizable one. -/
structure etcdhttp.healthAddrOk (P : http.Proto GF) (Fr : GName → IProp GF) : Prop where
  lin : ∀ p ∈ etcdhttp.healthLinPaths, etcdhttp.healthProtoOk P p (etcdhttp.healthLin Fr)
  sure : ∀ p ∈ etcdhttp.healthSurePaths, etcdhttp.healthProtoOk P p etcdhttp.healthSure

theorem etcdhttp.healthProtoOk_mono (P : http.Proto GF) (p : GoString) (G G' : GName → Bool → IProp GF)
    (h : ∀ γk b, □ G' γk b ⊢ □ G γk b) (hP : etcdhttp.healthProtoOk P p G) : etcdhttp.healthProtoOk P p G' := by
  intro R hR
  obtain ⟨h1, h2⟩ := hP R hR
  exact ⟨fun γk w => ⟨(h1 γk w).1, (h γk true).trans (h1 γk w).2.1, (h γk false).trans (h1 γk w).2.2⟩, h2⟩

/-- `/livez`'s facts: every check of it cannot fail. -/
theorem etcdhttp.healthAll_sure (S : GoString → Prop) (γk : GName) (b : Bool) :
    □ etcdhttp.healthAll (fun _ => etcdhttp.healthSure (GF := GF) γk) S b ⊢ □ etcdhttp.healthSure γk b := by
  cases b <;> simp only [etcdhttp.healthAll, etcdhttp.healthSure, ↓reduceIte, Bool.false_eq_true]
  · iintro #⟨%k, -, #H⟩
    iexfalso; iexact H
  · iintro -; imodintro; itrivial

/-- `/readyz`'s facts: with every check's success, the linearizable one's. -/
theorem etcdhttp.healthAll_readyz (Fr : GName → IProp GF) (S : GoString → Prop) (hS : S go!"linearizable_read")
    (γk : GName) (b : Bool) :
    □ etcdhttp.healthAll (etcdhttp.readyzFacts Fr γk) S b ⊢ □ etcdhttp.healthLin Fr γk b := by
  cases b <;> simp only [etcdhttp.healthAll, etcdhttp.healthLin, ↓reduceIte, Bool.false_eq_true]
  · iintro -; imodintro; itrivial
  · iintro #H
    imodintro
    ihave H1 := H $$ %(go!"linearizable_read") %hS
    simp only [etcdhttp.readyzFacts, etcdhttp.healthLin, ↓reduceIte]
    iexact H1

/-- A registered serializable `readCheck` cannot fail. -/
theorem etcdhttp.healthCheckOk_serializable (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c0 : w64) (f : GoFunc) :
    (□ ∀ (ctx : GoInterfaceOk) (c : w64) (Q : List EntryModel → IProp GF) (F : mvcc.Log),
        {{ etcdhttp.healthCtx ctx ∗ srvRdCall s E γr c ∗ kvDep γr.kv Q ∗ srvApi.kvLogLb E.γs F }}
          (App (Val #f) (Val #(GoInterface.ok ctx)))
        {{ (err : GoInterface), RET #err; srvRdCall s E γr c ∗
            ((⌜err = GoInterface.nil⌝ ∗ etcdhttp.healthReadOk E γr c F Q true) ∨
              (False ∗ readErrIs err)) }}) ⊢
      etcdhttp.healthCheckOk (srvRdCall s E γr c0) etcdhttp.healthSure f := by
  iintro #Hf
  unfold etcdhttp.healthCheckOk
  iintro !> %γk %ctx %Φ Hlc #Hctx Hcall HΦ
  iapply fupd_wp
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  imodintro
  ihave #Hc := etcdhttp.healthCtx_of_srvReq ctx $$ Hctx
  iapply Hf $$ %ctx %c0 %(fun _ => iprop(True)) %([] : mvcc.Log) %_ [Hcall] [HΦ]
  · iframe Hc Hcall HF
    iunfold kvDep; iright; ipureintro; rfl
  inext
  iintro %err ⟨Hcall, H⟩
  iapply HΦ $$ Hcall
  icases H with (⟨%he, -⟩ | ⟨%hf, -⟩)
  · ileft; isplitr
    · ipureintro; exact he
    simp only [etcdhttp.healthSure, ↓reduceIte]
    imodintro; itrivial
  · exact hf.elim

/-- A registered linearizable `readCheck`. -/
theorem etcdhttp.healthCheckOk_linearizable (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c0 : w64)
    (Fr : GName → IProp GF) (f : GoFunc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
    etcdhttp.healthFreshAt E γr c0 Fr ∗
    (□ ∀ (ctx : GoInterfaceOk) (c : w64) (Q : List EntryModel → IProp GF) (F : mvcc.Log),
        {{ etcdhttp.healthCtx ctx ∗ srvRdCall s E γr c ∗ kvDep γr.kv Q ∗ srvApi.kvLogLb E.γs F }}
          (App (Val #f) (Val #(GoInterface.ok ctx)))
        {{ (err : GoInterface), RET #err; srvRdCall s E γr c ∗
            ((⌜err = GoInterface.nil⌝ ∗ etcdhttp.healthReadOk E γr c F Q false) ∨
              (⌜err ≠ GoInterface.nil⌝ ∗ readErrIs err)) }}) ⊢
      etcdhttp.healthCheckOk (srvRdCall s E γr c0) (etcdhttp.healthLin Fr) f := by
  iintro ⟨#Perr, #Hfr, #Hf⟩
  unfold etcdhttp.healthCheckOk
  iintro !> %γk %ctx %Φ Hlc #Hctx Hcall HΦ
  ihave #Hc := etcdhttp.healthCtx_of_srvReq ctx $$ Hctx
  iunfold etcdhttp.healthFreshAt at Hfr
  ihave Hx := Hfr $$ %γk Hlc
  iapply wp_ncfupd _ _ rfl
  iapply ncfupd_wand
  isplitl [Hx]; · iexact Hx
  iintro ⟨%Q, %F, #Hd, #HF, #Hd2⟩
  iapply wp_ncfupd_post _ _ rfl
  iapply Hf $$ %ctx %c0 %Q %F %_ [Hcall] [HΦ]
  · iframe Hc Hcall HF; iexact Hd
  inext
  iintro %err ⟨Hcall, H⟩
  icases H with (⟨%he, #Hok⟩ | ⟨%he, #He⟩)
  · ihave Hx := Hd2 $$ Hok
    iapply ncfupd_wand
    isplitl [Hx]; · iexact Hx
    iintro #HFr
    iapply HΦ $$ Hcall
    ileft; isplitr
    · ipureintro; exact he
    simp only [etcdhttp.healthLin, ↓reduceIte]
    iexact HFr
  · iapply ncfupd_ret
    iapply HΦ $$ Hcall
    iright; isplitr
    · ipureintro; exact he
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl he
      | ok ei => exact ⟨ei, rfl⟩
    isplitl
    · iapply readErrIs_fmtErrorOk ei $$ Perr He
    simp only [etcdhttp.healthLin, Bool.false_eq_true, ↓reduceIte]
    imodintro; itrivial

/-- A registered check that always succeeds. -/
theorem etcdhttp.healthCheckOk_nil (Rs : IProp GF) (f : GoFunc) :
    (□ ∀ (ctx : GoInterface) (Φ : val → IProp GF), Φ #interface.nil -∗ WP (App (Val #f) (Val #ctx)) {{ Φ }}) ⊢
      etcdhttp.healthCheckOk Rs etcdhttp.healthSure f := by
  iintro #Hf
  unfold etcdhttp.healthCheckOk
  iintro !> %γk %ctx %Φ - - HRs HΦ
  iapply Hf $$ %(GoInterface.ok ctx) %Φ
  iapply HΦ $$ %interface.nil HRs
  ileft; isplitr
  · ipureintro; rfl
  simp only [etcdhttp.healthSure, ↓reduceIte]
  imodintro; itrivial

/-- **The checks `m`, each with its contract** (persistent), of the outcome facts `V γk k`: a registry being built. -/
def etcdhttp.healthChecksOk (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (m : GMap GoString GoFunc) :
    IProp GF :=
  iprop(□ ∀ (k : GoString) (f : GoFunc), ⌜(m !! k) = some f⌝ -∗ etcdhttp.healthCheckOk Rs (fun γk => V γk k) f)

instance etcdhttp.healthChecksOk_persistent (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF)
    (m : GMap GoString GoFunc) : Persistent (etcdhttp.healthChecksOk Rs V m) := by
  unfold etcdhttp.healthChecksOk; infer_instance

theorem etcdhttp.healthChecksOk_empty (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) :
    ⊢ etcdhttp.healthChecksOk Rs V ∅ := by
  unfold etcdhttp.healthChecksOk
  iintro !> %k %f %h
  simp at h

theorem etcdhttp.healthChecksOk_insert (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF)
    (m : GMap GoString GoFunc) (n : GoString) (c : GoFunc) :
    etcdhttp.healthChecksOk Rs V m ∗ etcdhttp.healthCheckOk Rs (fun γk => V γk n) c ⊢
      etcdhttp.healthChecksOk Rs V (<[n := c]> m) := by
  unfold etcdhttp.healthChecksOk
  iintro ⟨#Hm, #Hc⟩ !> %k %f %h
  by_cases hk : n = k
  · subst hk
    rw [GMap.lookup_insert] at h
    cases h
    iexact Hc
  · rw [GMap.lookup_insert_ne _ _ hk] at h
    iapply Hm $$ %k %f %h

end defs

end EtcdGrove
end Perennial
