/-
**The premises of `k8s_robust_single_process` before and after `EnableTracing`'s new rule** (#102, "A1", 2026-12-26; Lean-first, no Rocq counterpart): a check for reviewers,
used by no proof.

The theorem's hypotheses hold `bootstrap`'s contract at every member (`k8s_etcd3N.premises`, `k8s_compactorN.premises`), whose precondition has `isPkgInit` of the server.
Until A1 that fact said that grpc's `EnableTracing` is `false` for good; since then it says `fixCell`. So the premises are now under `tracingOff`. Here:

* `serverInitOld`: `isPkgInit` of the server **as it was**. It is built from the packages' own facts by the recursion on imports that `isPkgInit` is, with one change: grpc's
  own fact is `grpcInitOld`, its text before A1 (`oldInit%` below; every other package keeps its own fact).
* `premisesAt I`: the premises with `I` in place of `isPkgInit` of the server. `etcd3_premises_eq`, `compactor_premises_eq`: today's are `premisesAt` of today's fact, under
  `tracingOff`.
* `etcd3_premises_of_old`, `compactor_premises_of_old`: **the premises of before A1 give today's.** So the theorem does not assume more than before.
* `premisesAt_old_of`: the converse, given the variable's `fixCell` (which today's grpc fact has) and `tracingOff`. Without the cell it has no proof: a read-only `EnableTracing` does not say that
  the start is over or that a package of `grpcFixers` is initialized. So today's premises are not stronger.

**Keep this file** (coordinator-E, #102 8093172683): no module imports it, and every full build compiles it (`lakefile.toml`, the glob `Proof.+`), so that the entailment is
checked again each time.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.ClusterN
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ClusterN
public meta import Lean.Elab.Term

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_all_tracing

open Iris Iris.BI Iris.ProofMode

/-! ## The old fact of a package, by the recursion of `isPkgInit` -/

section old
variable {PROP : Type _} [BI PROP] [BIAffine PROP]

/-- `D` with one part replaced: `new`, which `D` gives under `T`, and which gives `D` back under `F`. -/
structure Repl (T F D : PROP) where
  new : PROP
  fwd : iprop(T ∗ D) ⊢ new
  bwd : iprop(F ∗ new) ⊢ D

/-- unchanged -/
def Repl.same (T F D : PROP) : Repl T F D := ⟨D, sep_elim_right, sep_elim_right⟩

/-- both sides of a `∗` -/
def Repl.sep {T F A B : PROP} [Persistent T] [Persistent F] (a : Repl T F A) (b : Repl T F B) : Repl T F iprop(A ∗ B) where
  new := iprop(a.new ∗ b.new)
  fwd := by
    iintro ⟨#HT, HA, HB⟩
    isplitl [HA]
    · iapply a.fwd; iframe HA HT
    · iapply b.fwd; iframe HB HT
  bwd := by
    iintro ⟨#HF, HA, HB⟩
    isplitl [HA]
    · iapply a.bwd; iframe HA HF
    · iapply b.bwd; iframe HB HF

/-- a package: its imports and its own fact, as `isPkgInit_unfold` -/
def Repl.pkg {T F : PROP} [Persistent T] [Persistent F] (p : GoString) [IsPkgInit PROP p] (d : Repl T F (isPkgInitDeps (PROP := PROP) p))
    (i : Repl T F (isPkgInitDef (PROP := PROP) p)) : Repl T F (isPkgInit (PROP := PROP) p) where
  new := iprop(□ d.new ∗ □ i.new)
  fwd := by
    rw [isPkgInit_unfold]
    iintro ⟨#HT, #HD, #HI⟩
    isplitl
    · imodintro; iapply d.fwd; iframe HD HT
    · imodintro; iapply i.fwd; iframe HI HT
  bwd := by
    rw [isPkgInit_unfold]
    iintro ⟨#HF, #HD, #HI⟩
    isplitl
    · imodintro; iapply d.bwd; iframe HD HF
    · imodintro; iapply i.bwd; iframe HI HF

/-- With nothing replaced, the recursion gives the package's own fact. -/
theorem Repl.pkg_same {T F : PROP} [Persistent T] [Persistent F] (p : GoString) [IsPkgInit PROP p] :
    (Repl.pkg p (Repl.same T F _) (Repl.same T F _)).new = isPkgInit (PROP := PROP) p :=
  (isPkgInit_unfold p).symm

end old

section elab_
open Lean Meta Elab Term

/-- `(r, changed)`: a `Repl T F D` for the fact `D`, a `∗` of `isPkgInit`s and others; `r0 : Repl T F (isPkgInitDef p0)` replaces `p0`'s own fact. -/
meta partial def buildOld (T F p0 r0 : Lean.Expr) (memo : IO.Ref (Std.HashMap Lean.Expr (Lean.Expr × Bool))) (D : Lean.Expr) :
    MetaM (Lean.Expr × Bool) := do
  let same : MetaM (Lean.Expr × Bool) := return (← mkAppM ``Repl.same #[T, F, D], false)
  if D.isAppOfArity ``BIBase.sep 4 then
    let (a, ca) ← buildOld T F p0 r0 memo (D.getArg! 2)
    let (b, cb) ← buildOld T F p0 r0 memo (D.getArg! 3)
    if ca then return (← mkAppM ``Repl.sep #[a, b], true)
    if cb then return (← mkAppM ``Repl.sep #[a, b], true)
    return ← same
  unless D.isAppOf ``isPkgInit do return ← same
  let p := D.getArg! 2
  if let some r := (← memo.get)[p]? then return r
  let inst ← whnfD (D.getArg! 3)
  unless inst.isAppOfArity ``IsPkgInit.mk 5 do throwError "oldInit%: not an instance: {inst}"
  let (d, cd) ← buildOld T F p0 r0 memo (inst.getArg! 3)
  let mut r ← same
  if p == p0 then
    r := (← mkAppOptM ``Repl.pkg #[none, none, none, T, F, none, none, p, D.getArg! 3, d, r0], true)
  else if cd then
    let i ← mkAppM ``Repl.same #[T, F, inst.getArg! 4]
    let v ← mkAppOptM ``Repl.pkg #[none, none, none, T, F, none, none, p, D.getArg! 3, d, i]
    r := (← mkAuxDefinition (← mkAuxDeclName `old) (← mkAppM ``Repl #[T, F, D]) v (compile := false), true)
  memo.modify (·.insert p r)
  return r

/-- `oldInit% r0`: from `r0 : Repl T F (isPkgInitDef p0)`, the `Repl T F (isPkgInit p)` expected, with `p0`'s own fact replaced wherever `p` reaches it. -/
elab "oldInit% " r0:term : term <= ety => do
  let ety ← instantiateMVars ety
  let r0 ← instantiateMVars (← elabTerm r0 none)
  let t0 ← instantiateMVars (← inferType r0)
  unless t0.isAppOf ``Repl do throwError "oldInit%: {t0}"
  let D0 := t0.appArg!
  unless D0.isAppOf ``IsPkgInit.isPkgInitDef do throwError "oldInit%: {D0}"
  let args := ety.getAppArgs
  let memo ← IO.mkRef {}
  let n := args.size
  let (r, changed) ← buildOld args[n-3]! args[n-2]! (D0.getArg! 2) r0 memo args[n-1]!
  unless changed do throwError "oldInit%: nothing replaced"
  return r

end elab_

/-! ## grpc's fact before A1 -/

section grpc
open Iris.ProgramLogic Iris.Std
open _root_.Perennial.go_etcd_io.etcd.cache.v3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- `grpcInit`, its text before A1. -/
abbrev grpcInitOld : IProp GF :=
  iprop(globalAddr google_golang_org.grpc.EnableTracing ↦□ false ∗
    globalAddr google_golang_org.grpc.metadataFromOutgoingContextRaw ↦□
      (functions google_golang_org.grpc.metadata.fromOutgoingContextRaw [] : GoFunc) ∗
    globalAddr google_golang_org.grpc.globalServerOptions ↦□ (zero_val GoSlice) ∗
    globalAddr google_golang_org.grpc.globalDialOptions ↦□ (zero_val GoSlice) ∗
    globalAddr google_golang_org.grpc.globalPerTargetDialOptions ↦□ (zero_val GoSlice) ∗
    (∃ M : GMap GoString GoInterface, google_golang_org.grpc.resolver.resolverRegistry M ∗
      ⌜google_golang_org.grpc.resolver.regFrozen M⌝) ∗
    (∃ c : Loc, globalAddr google_golang_org.grpc.logger ↦□
      interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty) #c) ∗
    (∃ e1 e2 e3 e4 : Loc,
      globalAddr google_golang_org.grpc.errNoTransportSecurity ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e1 ∗
      globalAddr google_golang_org.grpc.errTransportCredsAndBundle ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e2 ∗
      globalAddr google_golang_org.grpc.errNoTransportCredsInBundle ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e3 ∗
      globalAddr google_golang_org.grpc.errTransportCredentialsMissing ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #e4) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.transportFailureCodes ↦□ sl ∗
      sl ↦*□ grpcTransportFailureCodes) ∗
    globalAddr google_golang_org.grpc.errTransportClosing ↦□
      google_golang_org.grpc.connectionError.mk go!"transport is closing" ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errStreamDone ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"the stream is done" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errHeaderListTooLarge ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"connection error: COMPRESSION_ERROR" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errMalformedFrame ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"grpc: malformed frame" : GoString) -∗
        WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) go!"Error" #x))
          (Val #())) {{ Φ }}) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.http2ErrConvTab ↦□ sl ∗
      sl ↦*□ grpcHttp2ErrConvTab) ∗
    globalAddr google_golang_org.grpc.grpcStatusDetailsBinHeader ↦□ (go!"grpc-status-details-bin" : GoString) ∗
    (∃ e : GoInterface, globalAddr google_golang_org.grpc.errIllegalHeaderWrite ↦□ e ∗
      ⌜e ≠ GoInterface.nil ∧ hasGRPCStatus e ∧ ∀ ii, e = GoInterface.ok ii →
        ii.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ∧ ∃ l : Loc, ii.v = #l⌝) ∗
    (∃ sl : GoSlice, globalAddr google_golang_org.grpc.http2ErrCodeNames ↦□ sl ∗
      sl ↦*□ grpcHttp2ErrCodeNames) ∗
    (∃ x : Loc, globalAddr google_golang_org.grpc.errConnClosing ↦□
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ∗
      x.[_root_.Perennial.errors.errorString, go!"s"] ↦□ (go!"grpc: the connection is closing" : GoString)) ∗
    (∃ e : GoInterface, globalAddr google_golang_org.grpc.ErrClientConnClosing ↦□ e ∗
      ⌜e ≠ GoInterface.nil ∧ hasGRPCStatus e ∧ ∀ ii, e = GoInterface.ok ii →
        ii.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ∧ ∃ l : Loc, ii.v = #l⌝ ∗ statusErrOk e) ∗
    ∃ dso : google_golang_org.grpc.serverOptions,
      globalAddr google_golang_org.grpc.defaultServerOptions ↦□ dso ∗ ⌜grpcDefaultSrvOpts dso⌝)

/-- the variable's `fixCell`, which grpc's fact has since A1 -/
abbrev tracingCell : IProp GF :=
  fixCell grpcFixers (globalAddr _root_.Perennial.google_golang_org.grpc.EnableTracing) false

/-- grpc's own fact, replaced by its old text. -/
def grpcOld : Repl (tracingOff (GF := GF)) (tracingCell (GF := GF)) (isPkgInitDef (PROP := IProp GF) pkg_id.google_golang_org.grpc) where
  new := grpcInitOld
  fwd := by
    change iprop(tracingOff ∗ grpcInit) ⊢ grpcInitOld
    unfold grpcInit grpcInitOld tracingOff
    iintro ⟨#HT, -, HR⟩
    isplitl []
    · iexact HT
    · iexact HR
  bwd := by
    change iprop(tracingCell ∗ grpcInitOld) ⊢ grpcInit
    unfold grpcInit grpcInitOld tracingCell
    iintro ⟨#HF, -, HR⟩
    isplitl []
    · iexact HF
    · iexact HR

end grpc

/-! ## The premises -/

section prem
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 4000000 in
/-- `isPkgInit` of the server, with grpc's own fact replaced. -/
def serverOld : Repl (tracingOff (GF := GF)) (tracingCell (GF := GF))
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver) :=
  oldInit% (grpcOld (GF := GF) (hG := hG))

/-- **`isPkgInit` of the server before A1.** -/
def serverInitOld : IProp GF := (serverOld (GF := GF) (hG := hG)).new

section contract
variable [MemStorReg GF]

/-- `bootstrapContract` with `I` in place of `isPkgInit` of the server. -/
def bootstrapContractAt (I : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) :
    IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
      ({{
        I ∗
        ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootRes cfg ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOk cfg γ id ctxs N dir b (Lk := Lk) (rd := rd) (Ir := Ir) }}))

instance bootstrapContractAt_persistent (I : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) :
    Persistent (bootstrapContractAt (GF := GF) I cfg U γ id ctxs N dir) := by
  unfold bootstrapContractAt; infer_instance

theorem bootstrapContractAt_now (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) :
    bootstrapContractAt (GF := GF) (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver) cfg U γ id ctxs N dir =
      bootstrapContract cfg U γ id ctxs N dir := rfl

/-- The contract is antitone in the fact, under a persistent `T`. -/
theorem bootstrapContractAt_mono (T I J : IProp GF) [Persistent T] (h : iprop(T ∗ J) ⊢ I)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString) :
    ⊢ T -∗ bootstrapContractAt I cfg U γ id ctxs N dir -∗ bootstrapContractAt J cfg U γ id ctxs N dir := by
  iintro #HT #H
  iunfold bootstrapContractAt at H
  iunfold bootstrapContractAt
  imodintro
  iintro %Lk %Ir %rd %Φ !> ⟨HJ, Hpre⟩ HΦ
  iapply H $$ %Lk %Ir %rd [HJ Hpre] HΦ
  iframe Hpre
  iapply h
  iframe HJ HT

end contract

/-- `etcdstart.bootPremise` with `I` in place of `isPkgInit` of the server. -/
def bootPremiseAt (I : IProp GF) (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64) :
    IProp GF :=
  iprop(□ ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft),
      ⌜cfgOk token name cfg ∧ Uok U ∧
        γ.vs = ps ∧ γ.rule = srvRule (W64 0) bootLog ∧ γ.boot = bootLog⌝ -∗
      letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapContractAt I cfg U γ id ctxs N dir)

instance bootPremiseAt_persistent (I : IProp GF) (N : Nat) (ps : List w64) (bootLog : List EntryM) (ctxs : List (List w8))
    (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64) :
    Persistent (bootPremiseAt (GF := GF) I N ps bootLog ctxs dir token name Uok id) := by
  unfold bootPremiseAt; infer_instance

/-- `bootPremiseAt` is antitone in the fact, under a persistent `T`. -/
theorem bootPremiseAt_mono (T I J : IProp GF) [Persistent T] (h : iprop(T ∗ J) ⊢ I) (N : Nat) (ps : List w64) (bootLog : List EntryM)
    (ctxs : List (List w8)) (dir : w64 → List GoString) (token name : GoString) (Uok : BootURLs → Prop) (id : w64) :
    ⊢ T -∗ bootPremiseAt I N ps bootLog ctxs dir token name Uok id -∗ bootPremiseAt J N ps bootLog ctxs dir token name Uok id := by
  iintro #HT #H
  iunfold bootPremiseAt at H
  iunfold bootPremiseAt
  imodintro
  iintro %cfg %U %γ %Hp
  letI : MemStorReg GF := ⟨γ.reg⟩
  iapply (bootstrapContractAt_mono T I J h cfg U γ id ctxs N dir) $$ HT
  iapply H
  ipureintro; exact Hp

/-- The two clusters' premises, at the members `ms` and the token `token`, with `I` in place of `isPkgInit` of the server. -/
def premisesAt (I : IProp GF) (ms : List GMember) (token : GoString) (N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    IProp GF :=
  iprop([∗list] m; id ∈ ms; ids,
    bootPremiseAt I N ps (LogEntry.toEntries boot 0) ctxs (etcd_putgetN.dirN ms ids) token m.Name' (urlsN ms m) id)

theorem premisesAt_mono (T I J : IProp GF) [Persistent T] (h : iprop(T ∗ J) ⊢ I) (ms : List GMember) (token : GoString) (N : Nat)
    (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    ⊢ T -∗ premisesAt I ms token N ids ps ctxs boot -∗ premisesAt J ms token N ids ps ctxs boot := by
  iintro #HT H
  iunfold premisesAt at H
  iunfold premisesAt
  iapply (BigSepL2.bigSepL2_impl) $$ H
  imodintro
  iintro %k %m %id %h1 %h2 Hm
  iapply (bootPremiseAt_mono T I J h) $$ HT Hm

/-- Today's premises of the etcd3 driver: today's fact, under `tracingOff`. -/
theorem etcd3_premises_eq (k N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    k8s_etcd3N.premises (GF := GF) k N ids ps ctxs boot = iprop(□ (tracingOff -∗
      premisesAt (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver) (k8s_etcd3N.members k) k8s_etcd3N.token N ids ps ctxs boot)) := rfl

/-- Today's premises of the compactor driver: today's fact, under `tracingOff`. -/
theorem compactor_premises_eq (k N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    k8s_compactorN.premises (GF := GF) k N ids ps ctxs boot = iprop(□ (tracingOff -∗
      premisesAt (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver) (k8s_compactorN.members k) k8s_compactorN.token N ids ps ctxs boot)) := rfl

/-- **The etcd3 driver's premises follow from the ones before A1.** -/
theorem etcd3_premises_of_old (k N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (h : ⊢ premisesAt (serverInitOld (GF := GF) (hG := hG)) (k8s_etcd3N.members k) k8s_etcd3N.token N ids ps ctxs boot) :
    ⊢ k8s_etcd3N.premises (GF := GF) k N ids ps ctxs boot := by
  rw [etcd3_premises_eq]
  imodintro
  iintro #HT
  unfold serverInitOld at h
  iapply (premisesAt_mono tracingOff _ _ (serverOld (GF := GF) (hG := hG)).fwd) $$ HT
  iapply h

/-- **The compactor driver's premises follow from the ones before A1.** -/
theorem compactor_premises_of_old (k N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (h : ⊢ premisesAt (serverInitOld (GF := GF) (hG := hG)) (k8s_compactorN.members k) k8s_compactorN.token N ids ps ctxs boot) :
    ⊢ k8s_compactorN.premises (GF := GF) k N ids ps ctxs boot := by
  rw [compactor_premises_eq]
  imodintro
  iintro #HT
  unfold serverInitOld at h
  iapply (premisesAt_mono tracingOff _ _ (serverOld (GF := GF) (hG := hG)).fwd) $$ HT
  iapply h

/-- **The converse, given the variable's `fixCell`**, for any premises of this form. -/
theorem premisesAt_old_of (ms : List GMember) (token : GoString) (N : Nat) (ids ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) :
    ⊢ tracingCell -∗ tracingOff -∗
      □ (tracingOff -∗ premisesAt (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver) ms token N ids ps ctxs boot) -∗
      premisesAt (serverInitOld (GF := GF) (hG := hG)) ms token N ids ps ctxs boot := by
  iintro #HF #HT #H
  unfold serverInitOld
  iapply (premisesAt_mono tracingCell _ _ (serverOld (GF := GF) (hG := hG)).bwd) $$ HF
  iapply H $$ HT

end prem

end k8s_all_tracing
end EtcdGrove
end Perennial
