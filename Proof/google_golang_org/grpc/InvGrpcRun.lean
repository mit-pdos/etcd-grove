/-
**grpc's server: the right to serve and the start** (Lean-first, no Rocq counterpart; history:
`notes/phase7-endstate.md`).

**The service table** (one table of both kinds). A registration is heap-free: `isGrpcRpcMd addr name Spec`
(`InvGrpc.lean`) and `isGrpcStreamMd addr name Up Spec` (`InvGrpcStream.lean`) say that `addr`'s table
`Svc`, set once with its protocols (`grpcAddrAt`, `InvGrpcWire.lean`), has an entry for `name` that a
caller meets (`grpcSvcAt`, `grpcStreamSvcAt`). What makes this sound is `Server.Serve`'s axiom, which
takes `grpcServeTok gs lis a Svc`: Go's configuration being built (`grpcSrvNew`) with the node's open
listener at `a`, `a` serving `Svc`, and `grpcServes Svc`: a clause per entry kind (`grpcServesEnt`), a
unary entry naming no stream (C3) and met by the handler `gs` registers under its name as a run
(`grpcRunOkMd`, the run contract: a run is given the fork's thread token without its top level, `threadTokBelowTop`, and one later
credit, returns that token; the top level backs the goroutine's unit of `handlersWG`, F4), a stream entry naming no unary method (C3's mirror) and met by the stream `gs` registers
under its name as a run (`grpcStreamRunOk`, or `grpcStreamRunEndOk` for a stream with a completion
predicate), through the conversions between the entry's content and
the handler's own. `Serve`'s post is `True`; its axiom says the server meets `Svc` on every connection
to `a`, as the opaque protocols `grpcCliPI Svc`/`grpcSrvPI Svc` state it: no program but grpc's
transport writes more there than a prefix of the client preface, or learns more of what it reads than `grpcCliPI_first` says (`notes/axiom-review/s2-interface.md`, C1 and
C2). There is no server name. **Wildcards** (D21, 2026-12-01): the right to serve has a second form,
`grpcServeTokOn`, a server built on a listener at a wildcard (`"0.0.0.0:p"`), every address the
listener takes serving `Svc` (`grpcLisAt`, `InvGrpcWire.lean`), so that the axiom's claim holds on
every connection the listener accepts; the first form is `grpcServeTokAt` (`grpcServeTok_at`).

**One process.** The single-process start (`grpc.start'`, a theorem) sets the address's table to Go's
configuration (`grpcStartSvc ics regs tys sms`: an entry for each registered unary method `tys` gives
registered models, whose spec is some spec its handler's run contract meets, `grpcGoSvc`; and the
streams `sms`, each at its content family `dn`) from what `Listen` left (`netAddrLeft`), allocating the
net library's registry and slot map in the same ghost step, and proves `grpcServes` of it
(`grpcServes_start`) and the streams' registrations; `grpc.serve` (a theorem) then registers each unary
method at the spec it is proved at.

**Streams** share one call protocol with unary calls in the end state (S3); until S3 the stream's
transport is `ClientConn.NewStream`'s axiom, paired with `Serve`'s: both ends share the stream's names
`γ` and the persistent stream specification; the client learns the dispatch `(a, md)` with each
response (`streamDispIs`), the handler is given `md` through its context.

**The pair's argument, as `Serve`'s and `Invoke`'s axioms rest on it.** One deposit, one run: grpc's
transparent retry resends only a stream the server never processed (`stream.go`, `shouldRetry`'s
unprocessed case); the program's clients have no retry policy, no hedging and no
`healthCheckConfig` (every client is made by the `NewClient` spec under `grpcResolverAt` and
`dialOptsAt`; without it grpc resends a processed trailers-only attempt, `stream.go:803-858`, test
T8b); and grpc makes no calls of its own (no client-side health checks, no ORCA out-of-band
streams). The message models are ones grpc may use (`grpcReqOk`, `grpcRepOk`: proved to be protobuf's codec, or
registered for the Go type): `Invoke`'s invoker contract (`grpcInvokerOk`) takes that of the caller's models
before the deposit, and a table's entry is at the wire parts of the handler's (`grpcServes`), which the two ends share. Go facts, not pair facts: `(name, mh, srv) ∈ c.regs` (Go's
dispatch), `grpcSrvChainAll c.ics`, `grpcSrvStreamChainAll c.sics`, `grpcDecOk`, `grpcRunCtx`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import Proof.net.ListenerOk
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

/-! ## Pure facts -/

section pure
variable [GooseExts]

theorem grpc_inj_of_nodup_map {α : Type _} {β : Type _} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, hxy => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd hxy.symm (h.1 y hy')
    · exact absurd hxy (h.1 x hx')
    · exact grpc_inj_of_nodup_map f l h.2 x hx' y hy' hxy

/-- Under the joint `Nodup`, two unary entries of one name are one entry. -/
theorem grpc_regs_unique (regs sregs : List (GoString × GoFunc × GoInterface)) (name : GoString)
    (mh mh' : GoFunc) (srv srv' : GoInterface)
    (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (H1 : (name, mh, srv) ∈ regs) (H2 : (name, mh', srv') ∈ regs) : mh = mh' ∧ srv = srv' := by
  have Hnd' : (regs.map Prod.fst).Nodup := by
    rw [List.map_append] at Hnd; exact (List.nodup_append.mp Hnd).1
  have := grpc_inj_of_nodup_map Prod.fst regs Hnd' _ H1 _ H2 rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

/-- Under the joint `Nodup`, two stream entries of one name are one entry. -/
theorem grpc_sregs_unique (regs sregs : List (GoString × GoFunc × GoInterface)) (name : GoString)
    (mh mh' : GoFunc) (srv srv' : GoInterface)
    (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (H1 : (name, mh, srv) ∈ sregs) (H2 : (name, mh', srv') ∈ sregs) : mh = mh' ∧ srv = srv' := by
  have Hnd' : (sregs.map Prod.fst).Nodup := by
    rw [List.map_append] at Hnd; exact (List.nodup_append.mp Hnd).2.1
  have := grpc_inj_of_nodup_map Prod.fst sregs Hnd' _ H1 _ H2 rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

end pure

/-! ## The registration and the accepted call -/

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The composed stream interceptor grpc calls, for the chain `sics`, with the resource `R`**
(persistent; as `grpcSrvChain` for streams: grpc's `chainStreamServerInterceptors`,
`server.go:1243-1276`: `nil` for no interceptor, the one interceptor, or grpc's closure, whose calls,
given `R`, are the chain's at `R`). The handler `h` is a function value (a `StreamDesc.Handler`), as
in the unary `grpcSrvChain`: a panic value there would unwind the call while the chain's
interceptors never see it. -/
def grpcSrvStreamChain (R : IProp GF) (sics : List GoFunc) (si : GoFunc) : IProp GF :=
  match sics with
  | [] => iprop(⌜si = func.nil⌝)
  | _ :: _ => iprop(⌜si ≠ func.nil⌝ ∗ □ ∀ (srv st info : val) (h : GoFunc) (Ψ : val → IProp GF),
      srvStreamChainWP R info sics #h srv st Ψ -∗
      R -∗ WP (App (App (App (App (Val #si) (Val srv)) (Val st)) (Val info)) (Val #h))
        {{ v, R ∗ Ψ v }})

instance grpcSrvStreamChain_persistent (R : IProp GF) (sics : List GoFunc) (si : GoFunc) :
    Persistent (grpcSrvStreamChain (GF := GF) R sics si) := by
  unfold grpcSrvStreamChain; cases sics <;> infer_instance

/-- **grpc's composed stream interceptor at every resource** (persistent; the Go fact a stream run is
given, `grpcAccepted`): as `grpcSrvChainAll`, true of grpc-go v1.84 because `chainStreamInterceptors`
and `getChainStreamHandler`'s closures are grpc's code, calling the next interceptor (or the
handler) synchronously on the run's goroutine and touching no resource of the program's. -/
def grpcSrvStreamChainAll (sics : List GoFunc) (si : GoFunc) : IProp GF :=
  iprop(□ ∀ R : IProp GF, grpcSrvStreamChain R sics si)

instance grpcSrvStreamChainAll_persistent (sics : List GoFunc) (si : GoFunc) :
    Persistent (grpcSrvStreamChainAll (GF := GF) sics si) := by
  unfold grpcSrvStreamChainAll; infer_instance

/-- A synchronous stream run with a completion predicate. The entire chain returns the sender's
token on success, so the transport can check the exact list against its half of the authority.
The persistent `finish` concerns that same list, even if the interceptor never called the handler.

A non-nil return after any response must have a nonzero status code. Before the first
response the exclusive send token at [] also suffices. Even an OK status there cannot
produce a nonempty received prefix. `srvErrOk` alone does not exclude a
`*status.Error` holding code zero. The model sends the status returned by `FromError` directly
(`models/grpc/server.go:1276-1287`, `status/status.go:96-110`), and the client treats code zero
as success (`stream.go:926-934`). The fallback `FromContextError` maps non-nil errors to
Canceled, DeadlineExceeded or Unknown. An error needs no completion evidence. -/
def grpcStreamRunEndOk {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface) (sics : List GoFunc)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (finish : StreamNames → List Rep.M → IProp GF) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (info : Loc),
      grpcStreamSpecAt Spec ci γ Dn -∗ threadTokBelowTop -∗ £ 1 -∗
      ⌜∃ ls : Loc, st = interface.mkOk
        (go.GoType.PointerType google_golang_org.grpc.serverStream.ty) #ls⌝ -∗
      srvRawStreamIs st γ Req Rep Up Dn ci cd -∗
      srvRecvTok (Req := Req) γ [] -∗ srvSendTok (Rep := Rep) γ [] -∗ streamAuxTok γ -∗
      srvStreamInfoIs info -∗
      srvStreamChainWP iprop(True) #info sics mh #srv #st
        (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗
          callerSupplied (go_etcd_io.etcd.cache.v3.srvErrOk err) ∗ threadTokBelowTop ∗
          ((⌜err ≠ GoInterface.nil⌝ ∗
             (srvSendTok (Rep := Rep) γ [] ∨
               ∃ c : w32, ⌜c ≠ W32 0⌝ ∗ go_etcd_io.etcd.cache.v3.statusCodeIs err c)) ∨
            (⌜err = GoInterface.nil⌝ ∗ ∃ xs : List Rep.M,
              srvSendTok (Rep := Rep) γ xs ∗ □ finish γ xs)))))

instance grpcStreamRunEndOk_persistent {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface)
    (sics : List GoFunc) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (finish : StreamNames → List Rep.M → IProp GF) :
    Persistent (grpcStreamRunEndOk mh srv sics Up Spec finish) := by
  unfold grpcStreamRunEndOk; infer_instance

/-- **What `gs` serves for the entry `ent` of the name `name`**: a clause per kind.
* A unary entry names no stream (C3 of `notes/axiom-review/s2-interface.md`: a unary call of a
  stream's name would run the stream's handler), and a unary method `gs` registers under its name has
  that entry, at its registered message models, met by its handler as a run (`grpcRunOkMd`); if the
  entry is flagged as never refusing (`GrpcEntry.nr`), by a run that returns `nil` or an error with
  no refusal's description (`grpcRunNRMd`: the run is the method handler's, so it covers grpc's
  `dec` and the server's interceptors).
* A stream entry names no unary method (C3's mirror: a `NewStream` of a unary method's name runs the
  wrapped unary handler on a stream, the model's `server.go:778-785`), and a stream `gs` registers
  under its name has that entry, at its registered message models: the entry's request content gives
  the handler's `Up`, the handler's specification holds at its own response content `Dns`, which gives
  the entry's `dn₀`, and the handler meets `Spec` as a run (`grpcStreamRunOk`). The server's own `Up`,
  `Spec` and `Dns` may mention its heap; the entry's do not.
* A `streamEnd` entry additionally requires the intercepted run to establish the entry's completion
  predicate on success (`grpcStreamRunEndOk`).
An entry `gs` does not register gets grpc's `Unimplemented` (no handler's description).
The reply model the handler is proved at meets `R` (a stream's, `S`): one grpc may use (`grpcServesEnt`), or one that
also bounds every reply (`grpcRepliesBounded`). -/
def grpcServesEntOf (R : ProtoMsgT GF → Prop) (S : StreamMsgT GF → Prop) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) : GrpcSvcEntry GF → IProp GF
  | .unary e => iprop(⌜name ∉ sregs.map Prod.fst⌝ ∗ ∀ (mh : GoFunc) (srv : GoInterface),
      ⌜(name, mh, srv) ∈ regs⌝ -∗
      ∃ (Req Rep : ProtoMsgT GF) (Spec : GrpcSpecMd Req.toProtoMsg Rep.toProtoMsg) (nr : Bool),
        ⌜grpcReqOk Req ∧ R Rep ∧
          e = ⟨Req.toProtoMsg.wire, Rep.toProtoMsg.wire, Spec, nr⟩⌝ ∗
        if nr then grpcRunNRMd #mh srv ics Spec else grpcRunOkMd #mh srv ics Spec)
  | .stream e => iprop(⌜name ∉ regs.map Prod.fst⌝ ∗ ∀ (mh : GoFunc) (srv : GoInterface),
      ⌜(name, mh, srv) ∈ sregs⌝ -∗
      ∃ (Req Rep : StreamMsgT GF) (up₀ : Nat → Req.M → IProp GF)
        (dn₀ : GrpcMd → StreamNames → Nat → Rep.M → IProp GF)
        (spec₀ : GrpcMd → StreamSpec Rep.toStreamMsg) (Up : Nat → Req.M → IProp GF)
        (Spec : GrpcMd → StreamSpec Rep.toStreamMsg)
        (Dns : GrpcMd → StreamNames → Nat → Rep.M → IProp GF),
        ⌜streamReqOk Req ∧ S Rep ∧
          e = ⟨Req.wire, Rep.wire, up₀, dn₀, spec₀⟩⌝ ∗
        (□ ∀ i m, up₀ i m -∗ Up i m) ∗ (□ ∀ md γ, Spec md γ (Dns md γ)) ∗
        (□ ∀ md γ j m, Dns md γ j m -∗ dn₀ md γ j m) ∗
        grpcStreamRunOk #mh srv sics Up Spec)
  | .streamEnd e finish => iprop(⌜name ∉ regs.map Prod.fst⌝ ∗ ∀ (mh : GoFunc) (srv : GoInterface),
      ⌜(name, mh, srv) ∈ sregs⌝ -∗
      ∃ (Req Rep : StreamMsgT GF) (up₀ : Nat → Req.M → IProp GF)
        (dn₀ : GrpcMd → StreamNames → Nat → Rep.M → IProp GF)
        (spec₀ : GrpcMd → StreamSpec Rep.toStreamMsg) (Up : Nat → Req.M → IProp GF)
        (Spec : GrpcMd → StreamSpec Rep.toStreamMsg)
        (Dns : GrpcMd → StreamNames → Nat → Rep.M → IProp GF)
        (finish₀ : StreamNames → List Rep.M → IProp GF),
        ⌜streamReqOk Req ∧ S Rep ∧
          GrpcSvcEntry.streamEnd e finish =
            .streamEnd ⟨Req.wire, Rep.wire, up₀, dn₀, spec₀⟩ finish₀⌝ ∗
        (□ ∀ i m, up₀ i m -∗ Up i m) ∗ (□ ∀ md γ, Spec md γ (Dns md γ)) ∗
        (□ ∀ md γ j m, Dns md γ j m -∗ dn₀ md γ j m) ∗
        grpcStreamRunEndOk #mh srv sics Up Spec finish₀)

/-- **What `gs` serves for the entry `ent` of the name `name`** (`grpcServesEntOf`), the handler's reply model any that
grpc may use. -/
def grpcServesEnt (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (ent : GrpcSvcEntry GF) : IProp GF :=
  grpcServesEntOf grpcRepOk streamRepOk ics sics regs sregs name ent

/-- **`gs` serves the table `Svc` with Go's chains `ics`, `sics`, methods `regs` and streams `sregs`**
(persistent; a clause per entry kind, `grpcServesEnt`). -/
def grpcServes (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) : IProp GF :=
  iprop(□ ∀ (name : GoString) (ent : GrpcSvcEntry GF), ⌜Svc name = some ent⌝ -∗
    grpcServesEnt ics sics regs sregs name ent)

instance grpcServes_persistent (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) :
    Persistent (grpcServes Svc ics sics regs sregs) := by
  unfold grpcServes; infer_instance

/-- **Every reply sent through the model is bounded**: its encoding is below `grpcMsgMax` (2 ^ 32), below `grpcReplyMax`,
so grpc's marshalling of it allocates no more than Go's `maxAlloc` (`InvGrpcServer.lean`, `grpcReplyMax`). Below
`grpcMsgMax`, not `grpcReplyMax`: a model's default `wireLen` is `grpcMsgMax`, "no bound known", which must not pass. A
registered model's explicit `wireLen` is trusted (`ProtoMsg.wireLen`'s doc); a converted one's bounds the content's size
(`CodecAtW`). -/
def ProtoMsgT.SendBounded (T : ProtoMsgT GF) : Prop :=
  ∀ (l : Loc) (m : T.M), T.send l m ⊢ ⌜T.wireLen m < grpcMsgMax⌝

/-- `ProtoMsgT.SendBounded`, of a stream's message. -/
def StreamMsgT.SendBounded (T : StreamMsgT GF) : Prop :=
  ∀ (l : Loc) (m : T.M), T.send l m ⊢ ⌜T.wireLen m < grpcMsgMax⌝

/-- **`gs` serves the table `Svc`, every reply bounded by the model its handler sends it through** (persistent): `grpcServes`
with each entry's reply model one that grpc may use **and** that bounds every reply (`SendBounded`). The other way to the
size premise of `Serve`'s trusted model than the workload premise `grpcRepliesFit`: a property of the handlers' own
models, which a program with bounded replies proves (the gRPC driver's `StringValue`). Until 2026-12-28 it bounded every
model grpc may use at the entry's wire part, whoever used it, which no table with a converted reply meets once a reply is
sent (`notes/axiom-review/grpc-codecok-switch.md`: the same model without its bound is one). At any converted type there is
a model it holds of (`ProtoMsgT.CodecOk.bounded`, `CodecOkBytes.lean`). -/
def grpcRepliesBounded (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) : IProp GF :=
  iprop(□ ∀ (name : GoString) (ent : GrpcSvcEntry GF), ⌜Svc name = some ent⌝ -∗
    grpcServesEntOf (fun T => grpcRepOk T ∧ T.SendBounded) (fun T => streamRepOk T ∧ T.SendBounded)
      ics sics regs sregs name ent)

/-- Bounded or not, the server serves its table. -/
theorem grpcServes_of_bounded (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) :
    grpcRepliesBounded Svc ics sics regs sregs ⊢ grpcServes Svc ics sics regs sregs := by
  unfold grpcRepliesBounded grpcServes grpcServesEnt grpcServesEntOf
  iintro #H !> %name %ent %he
  ispecialize H $$ %name %ent %he
  cases ent <;> simp only [grpcServesEntOf]
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact h
    iintro %mh %srv %hm
    ihave ⟨%Req, %Rep, %Spec, %nr, %hp, Hr⟩ := H $$ %mh %srv %hm
    iexists Req, Rep, Spec, nr
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1.1, hp.2.2⟩
    iexact Hr
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact h
    iintro %mh %srv %hm
    ihave ⟨%Req, %Rep, %up, %dn, %sp, %Up, %Spec, %Dns, %hp, Hr⟩ := H $$ %mh %srv %hm
    iexists Req, Rep, up, dn, sp, Up, Spec, Dns
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1.1, hp.2.2⟩
    iexact Hr
  · icases H with ⟨%h, H⟩
    isplitr
    · ipureintro; exact h
    iintro %mh %srv %hm
    ihave ⟨%Req, %Rep, %up, %dn, %sp, %Up, %Spec, %Dns, %fin, %hp, Hr⟩ := H $$ %mh %srv %hm
    iexists Req, Rep, up, dn, sp, Up, Spec, Dns, fin
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1.1, hp.2.2⟩
    iexact Hr

/-- At a wire part naming no encodings, the only model grpc may use for a reply is the registered one. -/
theorem grpcRepOk.eq_reg {T T' : ProtoMsgT GF} {W : ProtoWire} (h : grpcRepOk T) (hw : T.toProtoMsg.wire = W)
    (he : W.enc = none) (hr : grpcRepModelOf GF W.ty = some T') : T = T' := by
  subst hw
  rcases h with ⟨-, h⟩ | ⟨_, _, _, _, _, _, h, -⟩
  · exact Option.some.inj (h.symm.trans hr)
  · have he' : T.enc = none := he
    rw [he'] at h; cases h

/-- `grpcRepOk.eq_reg`, of a stream's reply. -/
theorem streamRepOk.eq_reg {T T' : StreamMsgT GF} {W : ProtoWire} (h : streamRepOk T)
    (hw : T.toStreamMsg.wire = W) (he : W.enc = none) (hr : streamRepModelOf GF W.ty = some T') : T = T' := by
  subst hw
  rcases h with ⟨-, h⟩ | ⟨_, _, _, _, _, _, h, -⟩
  · exact Option.some.inj (h.symm.trans hr)
  · have he' : T.enc = none := he
    rw [he'] at h; cases h

instance grpcRepliesBounded_persistent (Svc : GrpcSvc GF) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) :
    Persistent (grpcRepliesBounded Svc ics sics regs sregs) := by
  unfold grpcRepliesBounded; infer_instance

/-- **The right to serve `gs` on `lis` at the valid address `a`, for the table `Svc`** (the
specific-address form of `grpcServeTok`): Go's configuration `c` of `gs`, being built (`grpcSrvNew`),
with the node's open listener at `a`; full names jointly distinct; the replies' size premise, or (since grpc-trusted-T, T9)
the handlers' own reply models bounding every reply (`grpcRepliesBounded`); `a` serving `Svc`
(`grpcAddrAt`); `gs` serving `Svc` (`grpcServes`). Until 2026-12-01 this was `grpcServeTok` itself. -/
def grpcServeTokAt (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
    grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗
    ⌜grpcSrvNodup c⌝ ∗ (⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc c.ics c.sics c.regs c.sregs) ∗
    (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
      grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc) ∗
    grpcServes Svc c.ics c.sics c.regs c.sregs)

/-- **The right to serve `gs` on `lis` at `la`, a valid address or a wildcard, for the table `Svc`**
(the wildcard form of `grpcServeTok`; D21, quepaxa-plain plan §9 axiom 10, 2026-12-01): Go's
configuration `c` of `gs`, being built (`grpcSrvNew`), with the node's open listener at `la`
(`netListenerOpenOn`: `"0.0.0.0:p"` and the other wildcards of `listenOk`); full names jointly
distinct; the handlers' own reply models bounding every reply (`grpcRepliesBounded`: no
`grpcRepliesFit` branch, the workload premise is not extended to it); every address `la` takes
serving `Svc` (`grpcLisAt`: for a wildcard, every valid address with its port); `gs` serving `Svc`
(`grpcServes`). -/
def grpcServeTokOn (gs : Loc) (lis : GoInterface) (la : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
    grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpenOn lis la ∗
    ⌜grpcSrvNodup c⌝ ∗ grpcRepliesBounded Svc c.ics c.sics c.regs c.sregs ∗
    (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
      grpcLisAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc) ∗
    grpcServes Svc c.ics c.sics c.regs c.sregs)

/-- **The right to serve `gs` on any listener `lis` at `a`, for the table `Svc`** (the contract form of `grpcServeTok`; real
start-up, T2b, 2026-12-24): `lis` need not be a `*net.TCPListener`. `lisServe` (`Proof/net/ListenerOk.lean`, whose header
lists what `Serve` calls on it and on its connections, by the source) says that `Accept` gives connections dialed to an address
that `a` takes, by grpc's protocols for `Svc`, over the same ghost names as the address's fact; any thread may close it
(`lisClosable`). The rest is as in the other two forms: at a valid address (`grpcAddrAt`) under either size premise, or at a
valid address or a wildcard (`grpcLisAt`) with the replies bounded. -/
def grpcServeTokLis (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
    grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ ⌜grpcSrvNodup c⌝ ∗
    (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
      lisServe lis (netAccepted (π := π) a (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗
      (((⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc c.ics c.sics c.regs c.sregs) ∗
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc) ∨
        (grpcRepliesBounded Svc c.ics c.sics c.regs c.sregs ∗ grpcLisAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc))) ∗
    grpcServes Svc c.ics c.sics c.regs c.sregs)

/-- **The right to serve `gs` on `lis` at `a`, for the table `Svc`** (what `gs.Serve(lis)` takes): at
a valid address (`grpcServeTokAt`, which every server until 2026-12-01 makes: `grpcServeTok_at`), or at
a valid address or a wildcard with every address it takes serving `Svc` (`grpcServeTokOn`; D21,
quepaxa-plain plan §9 axiom 10); or on a listener of any type that meets the contract `lisServe` (`grpcServeTokLis`). -/
def grpcServeTok (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(grpcServeTokAt gs lis a Svc ∨ grpcServeTokOn gs lis a Svc ∨ grpcServeTokLis gs lis a Svc)

/-- The specific-address form is the right to serve. -/
theorem grpcServeTok_at (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) :
    grpcServeTokAt gs lis a Svc ⊢ grpcServeTok gs lis a Svc := by
  unfold grpcServeTok
  iintro H
  ileft
  iexact H

/-- The wildcard form is the right to serve. -/
theorem grpcServeTok_on (gs : Loc) (lis : GoInterface) (la : GoString) (Svc : GrpcSvc GF) :
    grpcServeTokOn gs lis la Svc ⊢ grpcServeTok gs lis la Svc := by
  unfold grpcServeTok
  iintro H
  iright
  ileft
  iexact H

/-- The contract form is the right to serve. -/
theorem grpcServeTok_lis (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) :
    grpcServeTokLis gs lis a Svc ⊢ grpcServeTok gs lis a Svc := by
  unfold grpcServeTok
  iintro H
  iright
  iright
  iexact H

/-- **Go's configuration's entry for a registered method is met by its handler** (one process): under
distinct full names, the handler `gs` registers under `name` meets `grpcGoEntry`'s spec, whose
caller's run contract is the registered handler's (`grpc_regs_unique`). -/
theorem grpcRunOkMd_goEntry (ics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hin : (name, mh, srv) ∈ regs) :
    ⊢ grpcRunOkMd (Req := Req.toProtoMsg) (Rep := Rep.toProtoMsg) #mh srv ics
      (grpcGoEntry ics regs name Req Rep).spec := by
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, Hmd, HS⟩
  unfold grpcGoEntry
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases HS with ⟨%mh', %srv', %S, %hin', #Hrun, HS⟩
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hin hin'
  iunfold grpcRunOkMd at Hrun
  iapply Hrun $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch Hmd HS] HΨ
  iframe
  unfold grpcSpecAt
  iexists md
  iframe

/-- **Go's configuration's flagged entry for a registered method is met by its handler as a run that
never refuses** (one process; #92): as `grpcRunOkMd_goEntry`, the flagged entry's caller giving the
registered handler's never-refusing run contract (`grpcGoEntry`'s `nr`). -/
theorem grpcRunNRMd_goEntry (ics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hin : (name, mh, srv) ∈ regs) :
    ⊢ grpcRunNRMd (Req := Req.toProtoMsg) (Rep := Rep.toProtoMsg) #mh srv ics
      (grpcGoEntry ics regs name Req Rep true).spec := by
  unfold grpcRunNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, Hmd, HS⟩
  unfold grpcGoEntry
  simp only [↓reduceIte]
  icases HS with ⟨%mh', %srv', %S, %hin', #Hrun, HS⟩
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hin hin'
  iunfold grpcRunNRMd at Hrun
  iapply Hrun $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch Hmd HS] HΨ
  iframe
  unfold grpcSpecAt
  iexists md
  iframe

/-- **Go's configuration as a table** (one process): the unary
methods as `grpcGoSvc` has them (an entry for each registered method `tys` gives models for), then the
streams `sms` (the first of a name), each at its registered models, its content and specification,
and its response content `dn`. The single-process start sets the address's table to it
(`grpc.start'`). The unary entries of the names `nrs` flags are flagged as never refusing (#92; by
default none is). -/
def grpcStartSvc (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool := fun _ => false) :
    GrpcSvc GF := fun name =>
  match grpcGoSvc ics regs tys nrs name with
  | some e => some e
  | none => (sms.find? (fun m => decide (m.name = name))).map fun m =>
      .stream ⟨m.Req.wire, m.Rep.wire, m.Up, m.dn, m.spec⟩

theorem grpcStartSvc_go (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (name : GoString) (e : GrpcSvcEntry GF) (nrs : GoString → Bool)
    (h : grpcGoSvc ics regs tys nrs name = some e) :
    grpcStartSvc ics regs tys sms nrs name = some e := by
  simp only [grpcStartSvc, h]

theorem grpcGoSvc_none (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (name : GoString)
    (h : name ∉ regs.map Prod.fst) (nrs : GoString → Bool := fun _ => false) :
    grpcGoSvc ics regs tys nrs name = none := by
  simp [grpcGoSvc, h]

/-- An entry of `grpcGoSvc` is a registered unary method's, at the models `tys` gives. -/
theorem grpcGoSvc_inv (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (name : GoString)
    (ent : GrpcSvcEntry GF) (nrs : GoString → Bool) (h : grpcGoSvc ics regs tys nrs name = some ent) :
    name ∈ regs.map Prod.fst ∧ ∃ Req Rep, tys name = some (Req, Rep) ∧
      ent = .unary (grpcGoEntry ics regs name Req Rep (nrs name)) := by
  unfold grpcGoSvc at h
  by_cases hm : name ∈ regs.map Prod.fst
  · simp only [hm, if_true, Option.map_eq_some_iff] at h
    obtain ⟨⟨Req, Rep⟩, hty, rfl⟩ := h
    exact ⟨hm, Req, Rep, hty, rfl⟩
  · simp [hm] at h

/-- A stream of `sms`, registered, whose name no other stream of `sms` has, is `grpcStartSvc`'s
entry for its name. -/
theorem grpcStartSvc_stream (ics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs) (hsnd : (sms.map (·.name)).Nodup)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (m : GrpcStreamMethod GF) (hm : m ∈ sms)
    (nrs : GoString → Bool := fun _ => false) :
    grpcStartSvc ics regs tys sms nrs m.name =
      some (.stream ⟨m.Req.wire, m.Rep.wire, m.Up, m.dn, m.spec⟩) := by
  have hnr : m.name ∉ regs.map Prod.fst := by
    intro hr
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 m.name hr m.name
      (List.mem_map.2 ⟨_, hsms m hm, rfl⟩) rfl
  have hfind : sms.find? (fun m' => decide (m'.name = m.name)) = some m := by
    cases hf : sms.find? (fun m' => decide (m'.name = m.name)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf m hm)
    | some m' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at h1
      have h3 : m' = m := grpc_inj_of_nodup_map (fun x : GrpcStreamMethod GF => x.name) sms hsnd m' h2 m hm h1
      rw [h3]
  simp [grpcStartSvc, grpcGoSvc_none ics regs tys m.name hnr nrs, hfind]

/-- An entry of `grpcStartSvc` is `grpcGoSvc`'s, or a stream of `sms`'s at its name. -/
theorem grpcStartSvc_inv (ics : List GoFunc) (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (name : GoString) (ent : GrpcSvcEntry GF) (nrs : GoString → Bool)
    (h : grpcStartSvc ics regs tys sms nrs name = some ent) :
    grpcGoSvc ics regs tys nrs name = some ent ∨
      ∃ m ∈ sms, m.name = name ∧ ent = .stream ⟨m.Req.wire, m.Rep.wire, m.Up, m.dn, m.spec⟩ := by
  unfold grpcStartSvc at h
  cases hg : grpcGoSvc ics regs tys nrs name with
  | some e =>
    simp only [hg] at h
    left
    exact h
  | none =>
    simp only [hg, Option.map_eq_some_iff] at h
    right
    obtain ⟨m, hf, rfl⟩ := h
    have h1 := List.find?_some hf
    simp only [decide_eq_true_eq] at h1
    exact ⟨m, List.mem_of_find?_eq_some hf, h1, rfl⟩

/-- **Go's configuration serves its table** (one process): a unary entry of `grpcStartSvc` is a
registered unary method's, so it names no stream (distinct full names), at the models `tys` gives
(registered, `htys`), met by its handler (`grpcRunOkMd_goEntry`); a stream entry is a registered
stream's of `sms`, so it names no unary method, at its registered models, with the identity
conversions, met by its handler (the premise). -/
theorem grpcServes_start (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF))
    (htys : ∀ n Req Rep, tys n = some (Req, Rep) →
      grpcReqOk Req ∧ grpcRepOk Rep)
    (sms : List (GrpcStreamMethod GF)) (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (nrs : GoString → Bool := fun _ => false) :
    □ ([∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗
        □ ∀ md γ, m.spec md γ (m.dn md γ)) ⊢
    grpcServes (grpcStartSvc ics regs tys sms nrs) ics sics regs sregs := by
  iintro #Hms
  unfold grpcServes
  iintro !> %name %ent %he
  rcases grpcStartSvc_inv ics regs tys sms name ent nrs he with hg | ⟨m, hm, rfl, rfl⟩
  · obtain ⟨hmem, Req, Rep, hty, rfl⟩ := grpcGoSvc_inv ics regs tys name ent nrs hg
    simp only [grpcServesEnt, grpcServesEntOf]
    isplitr
    · ipureintro
      intro hs
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 name hmem name hs rfl
    iintro %mh %srv %hin
    iexists Req, Rep, (grpcGoEntry ics regs name Req Rep (nrs name)).spec, nrs name
    isplitr
    · ipureintro
      exact ⟨(htys name Req Rep hty).1, (htys name Req Rep hty).2, rfl⟩
    cases hnr : nrs name
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply grpcRunOkMd_goEntry ics regs sregs name mh srv Req Rep hnd hin
    · simp only [↓reduceIte]
      iapply grpcRunNRMd_goEntry ics regs sregs name mh srv Req Rep hnd hin
  · simp only [grpcServesEnt, grpcServesEntOf]
    isplitr
    · ipureintro
      intro hr
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 m.name hr m.name
        (List.mem_map.2 ⟨_, hsms m hm, rfl⟩) rfl
    iintro %mh %srv %hin
    obtain ⟨rfl, rfl⟩ := grpc_sregs_unique regs sregs m.name m.handler mh m.srv srv hnd (hsms m hm) hin
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    ihave #Hm := BigSepL.bigSepL_lookup (Φ := fun _ (m : GrpcStreamMethod GF) =>
      iprop(grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗ □ ∀ md γ, m.spec md γ (m.dn md γ)))
      hi $$ Hms
    icases Hm with ⟨#Hrun, #Hsp⟩
    iexists m.Req, m.Rep, m.Up, m.dn, m.spec, m.Up, m.spec, m.dn
    isplitr
    · ipureintro
      exact ⟨m.reqReg, m.repReg, rfl⟩
    isplitr
    · imodintro
      iintro %i %x Hx
      iexact Hx
    isplitr
    · iexact Hsp
    isplitr
    · imodintro
      iintro %md %γ %j %x Hx
      iexact Hx
    iexact Hrun

/-- **The server listening at `addr` serves Go's configuration, with the unary chain `ics`, the unary
methods `regs` at the models `tys`, and the streams `sms`, the unary methods `nrs` flags never refusing**
(persistent): `addr`'s table is `grpcStartSvc ics regs tys sms nrs`. Made by `grpc.start'`. -/
def grpcServerAt (addr : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool := fun _ => false) : IProp GF :=
  iprop(∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
    grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) addr (grpcStartSvc ics regs tys sms nrs))

instance grpcServerAt_persistent (addr : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool) :
    Persistent (grpcServerAt (GF := GF) addr ics regs tys sms nrs) := by
  unfold grpcServerAt; infer_instance

/-- **Serving, at a table some of whose methods are flagged** (a theorem; #92): the methods `ms` of the
server at `addr` with the unary chain `ics`, the registrations `regs`, the table's models `tys` and
the flags `nrs` (`grpcServerAt`, made by `grpc.start'`), none of them flagged, each registered with
its handler and service, at its models, and meeting its run contract (`grpcRunOkMd`), are registered
at `addr` (`isGrpcRpcMd`): the table's entry is met by the method's spec (`isGrpcRpcMd_of_addr`,
`isGrpcRpcMd_mono_wand`). What runs the handlers is `Server.Serve` (its trust-boundary axiom). -/
theorem grpc.serveWith (addr : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool) (ms : List (GrpcMethod GF)) :
    (∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs) →
    (∀ m ∈ ms, tys m.name = some (m.Req, m.Rep)) →
    (∀ m ∈ ms, nrs m.name = false) →
    grpcServerAt addr ics regs tys sms nrs ∗
      □ ([∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec) ⊢
    |={⊤}=> [∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec := by
  intro hreg hty hnr
  iintro ⟨#Hs, #Hms⟩
  iunfold grpcServerAt at Hs
  icases Hs with ⟨%hX, %π, %σ, #Ha⟩
  imodintro
  have Hm : iprop(□ grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) addr
      (grpcStartSvc ics regs tys sms nrs)) ⊢
      [∗list] m ∈ ms, (grpcRunOkMd #m.handler m.srv ics m.spec -∗ isGrpcRpcMd addr m.name m.spec) :=
    BigSepL.bigSepL_intro (fun _ m hk => by
      have hm : m ∈ ms := List.mem_of_getElem? hk
      have he := grpcStartSvc_go ics regs tys sms m.name _ nrs
        (grpcGoSvc_some ics regs tys m.name m.handler m.srv m.Req m.Rep (hreg m hm) (hty m hm) nrs)
      rw [hnr m hm] at he
      have he' : grpcStartSvc ics regs tys sms nrs m.name = some (.unary ⟨m.Req.toProtoMsg.wire,
          m.Rep.toProtoMsg.wire, (grpcGoEntry ics regs m.name m.Req m.Rep false).spec, false⟩) := he
      iintro #Ha #Hr
      ihave Hg0 := isGrpcRpcMd_of_addr (Req := m.Req.toProtoMsg) (Rep := m.Rep.toProtoMsg) addr m.name
          (grpcStartSvc ics regs tys sms nrs) (grpcGoEntry ics regs m.name m.Req m.Rep false).spec false
          he' $$ Ha
      iapply (isGrpcRpcMd_mono_wand (Req := m.Req.toProtoMsg) (Rep := m.Rep.toProtoMsg) addr m.name
        (grpcGoEntry ics regs m.name m.Req m.Rep false).spec m.spec) $$ [] Hg0
      imodintro
      iintro %md %x %Φ %Ψe HS
      imodintro
      unfold grpcGoEntry
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists m.handler, m.srv, m.spec
      isplitr
      · ipureintro; exact hreg m hm
      iframe HS
      iexact Hr)
  ihave Hw := Hm $$ []
  · imodintro; iexact Ha
  iapply BigSepL.bigSepL_wand $$ Hms Hw

/-- **Serving** (a theorem): `grpc.serveWith` at a table with no flagged method (`grpc.start'`'s
default). -/
theorem grpc.serve (addr : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (ms : List (GrpcMethod GF)) :
    (∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs) →
    (∀ m ∈ ms, tys m.name = some (m.Req, m.Rep)) →
    grpcServerAt addr ics regs tys sms ∗
      □ ([∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv ics m.spec) ⊢
    |={⊤}=> [∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec := fun hreg hty =>
  grpc.serveWith addr ics regs tys sms (fun _ => false) ms hreg hty (fun _ _ => rfl)

/-- **Serving methods that never refuse** (a theorem; #92, 2026-12-17, in place of the members' retired
no-refusal axiom): the methods `ms` of the server at `addr` (`grpcServerAt`, made by `grpc.start'`),
each flagged (`nrs`), registered with its handler and service, at its models, and meeting the
never-refusing run contract (`grpcRunNRMd`), are registered at `addr` (`isGrpcRpcMd`) and never refuse
there (`isGrpcRpcNR`, the flag a client reads: `isGrpcRpcNR_of_addr`). -/
theorem grpc.serveNR (addr : GoString) (ics : List GoFunc)
    (regs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF)) (sms : List (GrpcStreamMethod GF))
    (nrs : GoString → Bool) (ms : List (GrpcMethod GF)) :
    (∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs) →
    (∀ m ∈ ms, tys m.name = some (m.Req, m.Rep)) →
    (∀ m ∈ ms, nrs m.name = true) →
    grpcServerAt addr ics regs tys sms nrs ∗
      □ ([∗list] m ∈ ms, grpcRunNRMd #m.handler m.srv ics m.spec) ⊢
    |={⊤}=> [∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec ∗ isGrpcRpcNR addr m.name := by
  intro hreg hty hnr
  iintro ⟨#Hs, #Hms⟩
  iunfold grpcServerAt at Hs
  icases Hs with ⟨%hX, %π, %σ, #Ha⟩
  imodintro
  have Hm : iprop(□ grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) addr
      (grpcStartSvc ics regs tys sms nrs)) ⊢
      [∗list] m ∈ ms, (grpcRunNRMd #m.handler m.srv ics m.spec -∗
        isGrpcRpcMd addr m.name m.spec ∗ isGrpcRpcNR addr m.name) :=
    BigSepL.bigSepL_intro (fun _ m hk => by
      have hm : m ∈ ms := List.mem_of_getElem? hk
      have he := grpcStartSvc_go ics regs tys sms m.name _ nrs
        (grpcGoSvc_some ics regs tys m.name m.handler m.srv m.Req m.Rep (hreg m hm) (hty m hm) nrs)
      rw [hnr m hm] at he
      have he' : grpcStartSvc ics regs tys sms nrs m.name = some (.unary ⟨m.Req.toProtoMsg.wire,
          m.Rep.toProtoMsg.wire, (grpcGoEntry ics regs m.name m.Req m.Rep true).spec, true⟩) := he
      iintro #Ha #Hr
      isplitl []
      · ihave Hg0 := isGrpcRpcMd_of_addr (Req := m.Req.toProtoMsg) (Rep := m.Rep.toProtoMsg) addr
            m.name (grpcStartSvc ics regs tys sms nrs) (grpcGoEntry ics regs m.name m.Req m.Rep true).spec
            true he' $$ Ha
        iapply (isGrpcRpcMd_mono_wand (Req := m.Req.toProtoMsg) (Rep := m.Rep.toProtoMsg) addr m.name
          (grpcGoEntry ics regs m.name m.Req m.Rep true).spec m.spec) $$ [] Hg0
        imodintro
        iintro %md %x %Φ %Ψe HS
        imodintro
        unfold grpcGoEntry
        simp only [↓reduceIte]
        iexists m.handler, m.srv, m.spec
        isplitr
        · ipureintro; exact hreg m hm
        iframe HS
        iexact Hr
      iapply (isGrpcRpcNR_of_addr addr m.name (grpcStartSvc ics regs tys sms nrs) _ he' rfl) $$ Ha)
  ihave Hw := Hm $$ []
  · imodintro; iexact Ha
  iapply BigSepL.bigSepL_wand $$ Hms Hw

/-- **The single-process start** (a theorem): the server being built and a listener bound at `addr`, with what `Listen`
left (`netAddrLeft`), set `addr`'s table to Go's configuration (`grpcStartSvc ics regs tys sms`: the
unary methods `tys` gives models for, and the streams `sms`), in one ghost step that allocates the net
library's registry and slot map (`netProto_alloc`, `depSlots_alloc`), and give: the server at `addr`
(`grpcServerAt`, for `grpc.serve`), the streams' registrations (`isGrpcStreamMd`), and the right to
serve it (`grpcServeTok`). Each stream of `sms` is registered (`hsms`), of a name no other has
(`hsnd`), met by its handler as a run, its specification holding at its content `dn`. The unary
entries of the names `nrs` flags are flagged as never refusing (#92; none by default): their callers give
the handlers' never-refusing run contract, so the start needs nothing more of them, and `grpc.serveNR`
registers them with the flag. -/
theorem grpc.start' (gs : Loc) (lis : GoInterface) (addr : GoString) (ics sics : List GoFunc)
    (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface))
    (tys : GoString → Option (ProtoMsgT GF × ProtoMsgT GF))
    (htys : ∀ n Req Rep, tys n = some (Req, Rep) →
      grpcReqOk Req ∧ grpcRepOk Rep)
    (sms : List (GrpcStreamMethod GF)) (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs)
    (hsnd : (sms.map (·.name)).Nodup)
    (hfit : grpcRepliesFit) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (nrs : GoString → Bool := fun _ => false) :
    grpcSrvNew (GF := GF) gs ics sics svcs regs sregs ∗ netListenerAt lis addr ∗ netAddrLeft addr ∗
      □ ([∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ⊢
    |={⊤}=> grpcServerAt addr ics regs tys sms nrs ∗
      ([∗list] m ∈ sms, isGrpcStreamMd addr m.name m.Up m.spec) ∗
      grpcServeTok gs lis addr (grpcStartSvc ics regs tys sms nrs) := by
  iintro ⟨Hn, Hl, Hleft, #Hms⟩
  iunfold netListenerAt at Hl
  icases Hl with ⟨-, Hl⟩
  iunfold netAddrLeft at Hleft
  icases Hleft with ⟨%hX, Hp, #Hv, #Hti⟩
  imod netProto_alloc (Gg := hG.goose_globalGS) ⊤ with ⟨%π, #Hreg⟩
  imod depSlots_alloc (Gg := hG.goose_globalGS) ⊤ with ⟨%σ, #Hsl⟩
  imod grpc_addr_set_tok (Gg := hG.goose_globalGS) (π := π) (σ := σ) ⊤ addr
    (grpcStartSvc ics regs tys sms nrs) $$ Hreg Hsl Hp Hv Hti with #Ha
  ihave #Hsv := (grpcServes_start ics sics regs sregs tys htys sms hsms hnd nrs) $$ Hms
  imodintro
  isplitr [Hn Hl]
  · unfold grpcServerAt
    iexists hX, π, σ
    iexact Ha
  isplitr [Hn Hl]
  · have Hm : iprop(□ grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) addr
        (grpcStartSvc ics regs tys sms nrs)) ⊢
        [∗list] m ∈ sms, ((grpcStreamRunOk #m.handler m.srv sics m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) -∗ isGrpcStreamMd addr m.name m.Up m.spec) :=
      BigSepL.bigSepL_intro (fun _ m hk => by
        have hm : m ∈ sms := List.mem_of_getElem? hk
        have he := grpcStartSvc_stream ics regs sregs tys sms hsms hsnd hnd m hm nrs
        iintro #Ha ⟨-, #Hsp⟩
        iapply (isGrpcStreamMd_of_addr (Req := m.Req.toStreamMsg) (Rep := m.Rep.toStreamMsg)
          addr m.name (grpcStartSvc ics regs tys sms nrs) m.Up m.dn m.spec he) $$ [Ha Hsp]
        iframe Ha Hsp)
    ihave Hw := Hm $$ []
    · imodintro; iexact Ha
    iapply BigSepL.bigSepL_wand $$ Hms Hw
  iapply grpcServeTok_at
  unfold grpcServeTokAt
  iexists ({ ics := ics, sics := sics, regs := regs, sregs := sregs } : GrpcSrvCfg GF), svcs
  isplitl [Hn]
  · iexact Hn
  isplitl [Hl]
  · iexact Hl
  isplitr
  · ipureintro
    exact hnd
  isplitr
  · ileft; ipureintro; exact hfit
  isplitr
  · iexists hX, π, σ
    iexact Ha
  iexact Hsv

end reg

/-! ## The adapters: a handler's bundle from leveled pools -/

section levels
variable {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]

/-- Levels 0 to 3 of a thread token without its top level, and the rest (`5 ≤ T`). -/
theorem threadTokBelowTop_levels0123 (HT : 5 ≤ hT.threadBound) :
    threadTokBelowTop (GF := GF) ⊣⊢
      levelTok 0 ∗ levelTok 1 ∗ levelTok 2 ∗ levelTok 3 ∗ levelsToks 4 (hT.threadBound - 5) 1 := by
  have e : hT.threadBound - 1 = (hT.threadBound - 5) + 1 + 1 + 1 + 1 := by omega
  show levelsToks 0 (hT.threadBound - 1) 1 ⊣⊢ _
  rw [e]
  exact .rfl

/-- Levels 0 to 4 of a thread token without its top level, and the rest (`6 ≤ T`). -/
theorem threadTokBelowTop_levels01234 (HT : 6 ≤ hT.threadBound) :
    threadTokBelowTop (GF := GF) ⊣⊢
      levelTok 0 ∗ levelTok 1 ∗ levelTok 2 ∗ levelTok 3 ∗ levelTok 4 ∗
        levelsToks 5 (hT.threadBound - 6) 1 := by
  have e : hT.threadBound - 1 = (hT.threadBound - 6) + 1 + 1 + 1 + 1 + 1 := by omega
  show levelsToks 0 (hT.threadBound - 1) 1 ⊣⊢ _
  rw [e]
  exact .rfl

end levels

section adapt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The unary adapter** (Scope r5 §3.4, A4-MAJ-3): a handler proved against `grpcMethodOkMd` at
a bundle `levelTok 0 ∗ R₁ ∗ R₂ ∗ R₃` (the run's own level 0, per-type stage B3: the lease handlers'
level-0 pools, and three leveled pools, levels 1, 2, 3; abstract `IProp`s, not known timeless) meets
the run contract, at `5 ≤ T` (the run's levels 0-3 lie below the top level `T - 1`, which grpc's
`handlersWG` holds, F4): the run borrows each pool with its token's level (each loan gives
`▷ Rᵢ`), strips the joined later with the run's one credit, runs the handler, and gives the loans
back. Generic in the pools: B2/B3 instantiate it with `raftPool`, `I` and the run pool. -/
theorem grpcRunOkMd_of_pools {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep) (R₁ R₂ R₃ : IProp GF)
    (N₁ N₂ N₃ : Namespace) (γ₁ γ₂ γ₃ : GName) (HT : 5 ≤ threadBound GF) :
    □ grpcMethodOkMd mh srv ics iprop(levelTok 0 ∗ R₁ ∗ R₂ ∗ R₃) Spec ∗
      threadPool.isThreadPoolL N₁ 1 γ₁ R₁ ∗ threadPool.isThreadPoolL N₂ 2 γ₂ R₂ ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ R₃ ⊢
    grpcRunOkMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hp1, #Hp2, #Hp3⟩
  iunfold grpcMethodOkMd at Hm
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Htok, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  icases (threadTokBelowTop_levels0123 (GF := GF) HT).1 $$ Htok with ⟨H0, H1, H2, H3, H4⟩
  imod threadPool.borrowL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 H1] with ⟨HR1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 H2] with ⟨HR2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 H3] with ⟨HR3, Hl3⟩
  · iframe; iframe #
  ihave HR : iprop(▷ (R₁ ∗ R₂ ∗ R₃)) $$ [HR1 HR2 HR3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HR with HR
  iapply wp_fupd
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [H0 HR Hctx Hrc Hd Hch HSpec]
  · iframe
  inext
  iintro %resp %err ⟨⟨H0, HB1, HB2, HB3⟩, Hok, Herr, Hsrv⟩
  imod threadPool.giveBackL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 Hl1 HB1] with H1
  · iframe; iframe #
  imod threadPool.giveBackL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 HB2] with H2
  · iframe; iframe #
  imod threadPool.giveBackL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 HB3] with H3
  · iframe; iframe #
  imodintro
  iapply HΨ
  unfold callerSupplied
  iframe
  iapply (threadTokBelowTop_levels0123 (GF := GF) HT).2
  iframe

/-- An update before a stream chain's call is absorbed (`fupd_wp` at the chain's first call). -/
theorem srvStreamChainWP_fupd (R : IProp GF) (info : val) (ics : List GoFunc) (h srv st : val)
    (Ψ : val → IProp GF) :
    (|={⊤}=> srvStreamChainWP R info ics h srv st Ψ) ⊢ srvStreamChainWP R info ics h srv st Ψ := by
  cases ics with
  | nil =>
    unfold srvStreamChainWP
    iintro H HR
    iapply fupd_wp
    imod H
    imodintro
    iapply H $$ HR
  | cons ic ics =>
    unfold srvStreamChainWP
    iintro H %h' #Hh' HR
    iapply fupd_wp
    imod H
    imodintro
    iapply H $$ %h' Hh' HR

/-- A stream chain's postcondition may be weakened, with an update (`Ψ` is only its first call's
postcondition). -/
theorem srvStreamChainWP_wand (R : IProp GF) (info : val) (ics : List GoFunc) (h srv st : val)
    (Ψ Ψ' : val → IProp GF) :
    srvStreamChainWP R info ics h srv st Ψ ∗ (∀ v, Ψ v -∗ |={⊤}=> Ψ' v) ⊢
      srvStreamChainWP R info ics h srv st Ψ' := by
  cases ics with
  | nil =>
    unfold srvStreamChainWP
    iintro ⟨H, Hw⟩ HR
    iapply wp_fupd
    iapply wp_wand $$ [H HR]
    · iapply H $$ HR
    iintro %v ⟨HR, HΨ⟩
    imod Hw $$ HΨ
    imodintro
    iframe
  | cons ic ics =>
    unfold srvStreamChainWP
    iintro ⟨H, Hw⟩ %h' #Hh' HR
    iapply wp_fupd
    iapply wp_wand $$ [H HR]
    · iapply H $$ %h' Hh' HR
    iintro %v ⟨HR, HΨ⟩
    imod Hw $$ HΨ
    imodintro
    iframe

/-- **The stream adapter** (Scope r5 §3.4; B1b): a stream handler proved against
`grpcStreamMethodOk` at a bundle `levelTok 0 ∗ levelTok 4 ∗ R₁ ∗ R₂ ∗ R₃` (the run's own level 0,
B3; its level 4, which the handler lends a weak context's `Err()`, k8s 7f-4, Freeze addendum T-f';
and three leveled pools, levels 1, 2, 3), which it returns, meets the stream run contract: the run
borrows each pool with its token's level, strips the joined later with the run's one credit, runs
the chain, and gives the loans back, at `6 ≤ T` (the run's levels 0-4 lie below the top level, F4).
Generic in the pools, as `grpcRunOkMd_of_pools`. -/
theorem grpcStreamRunOk_of_pools {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface)
    (sics : List GoFunc) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (R₁ R₂ R₃ : IProp GF) (N₁ N₂ N₃ : Namespace) (γ₁ γ₂ γ₃ : GName) (HT : 6 ≤ threadBound GF) :
    □ grpcStreamMethodOk mh srv sics iprop(levelTok 0 ∗ levelTok 4 ∗ R₁ ∗ R₂ ∗ R₃) Up Spec ∗
      threadPool.isThreadPoolL N₁ 1 γ₁ R₁ ∗ threadPool.isThreadPoolL N₂ 2 γ₂ R₂ ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ R₃ ⊢
    grpcStreamRunOk mh srv sics Up Spec := by
  iintro ⟨#Hm, #Hp1, #Hp2, #Hp3⟩
  iunfold grpcStreamMethodOk at Hm
  icases Hm with ⟨-, #Hr⟩
  unfold grpcStreamRunOk
  iintro !> %γ %Dn %ci %cd %st %info HSp Htok Hlc - Hraw HR HT' Ha Hi
  iapply srvStreamChainWP_fupd
  icases (threadTokBelowTop_levels01234 (GF := GF) HT).1 $$ Htok with ⟨H0, H1, H2, H3, H4, H5⟩
  imod threadPool.borrowL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 H1] with ⟨HR1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 H2] with ⟨HR2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 H3] with ⟨HR3, Hl3⟩
  · iframe; iframe #
  ihave HRs : iprop(▷ (R₁ ∗ R₂ ∗ R₃)) $$ [HR1 HR2 HR3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HRs with HRs
  imodintro
  iapply srvStreamChainWP_wand
  ihave HRs : iprop(levelTok 0 ∗ levelTok 4 ∗ R₁ ∗ R₂ ∗ R₃) $$ [H0 H4 HRs]
  · iframe
  isplitl [HSp HRs Hraw HR HT' Ha Hi]
  · iapply Hr $$ HSp HRs Hraw HR HT' Ha Hi
  iintro %v ⟨%err, %Hv, #Hse, ⟨H0, H4, HB1, HB2, HB3⟩⟩
  imod threadPool.giveBackL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 Hl1 HB1] with H1
  · iframe; iframe #
  imod threadPool.giveBackL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 HB2] with H2
  · iframe; iframe #
  imod threadPool.giveBackL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 HB3] with H3
  · iframe; iframe #
  imodintro
  iexists err
  isplitr
  · ipureintro; exact Hv
  unfold callerSupplied
  iframe Hse
  iapply (threadTokBelowTop_levels01234 (GF := GF) HT).2
  iframe

/-! ### The run contracts before F4, which the current ones imply

Until F4 (2026-12-04) the run contracts gave the run the fork's whole thread token (`threadTok`); they
now give it the token without its top level (`threadTokBelowTop`), which `handlersWG` holds. The old
texts are kept here, unused by any spec, to state that the new contracts are stronger: a run given a
whole token frames its top level (`threadTok_top`). So `grpc.Server.Serve`'s precondition, which asks
the handlers to meet the run contracts, only became stronger (`notes/specs-only/ledger.md`). -/

/-- `grpcRunOkMd`'s text before F4: the run is given, and returns, the whole `threadTok`. -/
def grpcRunOkMdWhole {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc)
    (Spec : GrpcSpecMd Req Rep) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
    {{ threadTok ∗ £ 1 ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗
        grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
      (methodHandlerCall mh #srv #(GoInterface.ok ci) dec ui)
    {{ (resp err : GoInterface), RET (PairV #resp #err); threadTok ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
          ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ callerSupplied (go_etcd_io.etcd.cache.v3.srvErrOk err) }})

/-- **The run contract implies its text before F4** (`grpcRunOkMdWhole`): a run given a whole token
frames its top level. -/
theorem grpcRunOkMdC_old {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep) :
    grpcRunOkMd mh srv ics Spec ⊢ grpcRunOkMdWhole mh srv ics Spec := by
  iintro #Hm
  unfold grpcRunOkMdWhole
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  icases (threadTok_top (GF := GF)).1 $$ HT with ⟨HB, Htop⟩
  iunfold grpcRunOkMd at Hm
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HB Hlc Hctx Hrc Hd Hch HSpec]
  · iframe
  inext
  iintro %resp %err ⟨HB, Hok, Ho, #Hse⟩
  iapply HΨ
  iframe Hok Ho Hse
  iapply (threadTok_top (GF := GF)).2
  iframe

/-- `grpcRunNRMd`'s text before F4: the run is given, and returns, the whole `threadTok`. -/
def grpcRunNRMdWhole {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc)
    (Spec : GrpcSpecMd Req Rep) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
    {{ threadTok ∗ £ 1 ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗
        grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
      (methodHandlerCall mh #srv #(GoInterface.ok ci) dec ui)
    {{ (resp err : GoInterface), RET (PairV #resp #err); threadTok ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
          ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ callerSupplied (go_etcd_io.etcd.cache.v3.srvErrOk err) ∗
        (⌜err = GoInterface.nil⌝ ∨
          go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err) }})

/-- **The never-refusing run contract implies its text before F4** (`grpcRunNRMdWhole`), as
`grpcRunOkMdC_old` (review r24's C1). -/
theorem grpcRunNRMdC_old {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep) :
    grpcRunNRMd mh srv ics Spec ⊢ grpcRunNRMdWhole mh srv ics Spec := by
  iintro #Hm
  unfold grpcRunNRMdWhole
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  icases (threadTok_top (GF := GF)).1 $$ HT with ⟨HB, Htop⟩
  iunfold grpcRunNRMd at Hm
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HB Hlc Hctx Hrc Hd Hch HSpec]
  · iframe
  inext
  iintro %resp %err ⟨HB, Hok, Ho, #Hse, Hnr⟩
  iapply HΨ
  iframe Hok Ho Hse Hnr
  iapply (threadTok_top (GF := GF)).2
  iframe

/-- `grpcStreamRunOk`'s text before F4: the run is given, and returns, the whole `threadTok`. -/
def grpcStreamRunOkWhole {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface) (sics : List GoFunc)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (info : Loc),
      grpcStreamSpecAt Spec ci γ Dn -∗ threadTok -∗ £ 1 -∗
      ⌜∃ ls : Loc, st = interface.mkOk
        (go.GoType.PointerType google_golang_org.grpc.serverStream.ty) #ls⌝ -∗
      srvRawStreamIs st γ Req Rep Up Dn ci cd -∗
      srvRecvTok (Req := Req) γ [] -∗ srvSendTok (Rep := Rep) γ [] -∗ streamAuxTok γ -∗
      srvStreamInfoIs info -∗
      srvStreamChainWP iprop(True) #info sics mh #srv #st
        (fun v => iprop(∃ err : GoInterface, ⌜v = #err⌝ ∗ callerSupplied (go_etcd_io.etcd.cache.v3.srvErrOk err) ∗
          threadTok)))

/-- **The stream run contract implies its text before F4** (`grpcStreamRunOkWhole`), as
`grpcRunOkMdC_old`. -/
theorem grpcStreamRunOkC_old {Req Rep : StreamMsg GF} (mh : val) (srv : GoInterface)
    (sics : List GoFunc) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    grpcStreamRunOk mh srv sics Up Spec ⊢ grpcStreamRunOkWhole mh srv sics Up Spec := by
  iintro #Hm
  iunfold grpcStreamRunOk at Hm
  unfold grpcStreamRunOkWhole
  iintro !> %γ %Dn %ci %cd %st %info HSp Htok Hlc Hst Hraw HR HT' Ha Hi
  icases (threadTok_top (GF := GF)).1 $$ Htok with ⟨HB, Htop⟩
  iapply srvStreamChainWP_wand
  isplitl [HSp HB Hlc Hst Hraw HR HT' Ha Hi]
  · iapply Hm $$ HSp HB Hlc Hst Hraw HR HT' Ha Hi
  iintro %v ⟨%err, %Hv, #Hse, HB⟩
  imodintro
  iexists err
  isplitr
  · ipureintro; exact Hv
  iframe Hse
  iapply (threadTok_top (GF := GF)).2
  iframe

end adapt


end EtcdGrove
end Perennial
