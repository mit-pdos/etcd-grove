/-
**A client whose unary calls make one attempt** (#101 item 6, option 2, 2026-12-21; `notes/decisions.md` D21i (A),
re-done over D29's attempt modes): the vocabulary of `clientv3.Config{MaxUnaryRetries: 1}`, under which the retry
interceptor (`retry_interceptor.go`'s loop, `attempt < callOpts.max`) sends a call once, so an ordinary precondition
is spent by that one attempt. Lean-first (no Rocq counterpart).

- `etcdInterceptorOk1 ic`: the retry interceptor's contract (`etcdInterceptorOk`'s) for the caller's ordinary
  `▷ attemptPre …`: what an interceptor built with a retry bound of at most one gives (the proof: the
  interceptor's `max ≤ 1` case, stage (C));
- `etcdConnOnce conn addr`: a connection whose one unary interceptor meets it (persistent);
- `adminPre conn addr P`: a call's precondition, persistent (any number of attempts), or ordinary on such a connection;
- `onceClient cl`: the `*Client` `cl`'s connection is one (persistent): what `New` gives a client configured with
  `MaxUnaryRetries: 1` (stage (C)), and what the `Auth_<M>_dist.specO` forms take with an update fired at most
  once (`histAu1`).

Definitions only.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode in
/-- **The interceptor's contracts from one over every mode** (the shape `unaryClientInterceptor`'s proof gives):
the gated contracts of `.any` and `.write` (`etcdInterceptorOkG`) and, under `P`, of `.once`. -/
theorem etcdInterceptorOk_combine (c : Loc) (f : GoFunc) (P : Prop) :
    (□ ∀ (cconn : Loc) (ceps : List GoString) (md : AttemptMode),
        clientReady c cconn ceps -∗ ▷ isEtcdConn cconn ceps -∗ ⌜md = .once → P⌝ -∗
        etcdInterceptorOkM (GF := GF) md f) ⊢
      etcdInterceptorOkG c f ∗ □ (⌜P⌝ -∗ etcdInterceptorOk1G c f) := by
  iintro #Hgen
  isplitl []
  · unfold etcdInterceptorOkG
    iintro !> %cconn %ceps #Hready #Hcg
    iapply etcdInterceptorOkM_split
    iintro !> %md %Hne
    iapply Hgen $$ Hready Hcg
    ipureintro; intro h; exact absurd h Hne
  · iintro !> %Hm1
    unfold etcdInterceptorOk1G etcdInterceptorOk1
    iintro !> %cconn %ceps #Hready #Hcg
    iapply Hgen $$ Hready Hcg
    ipureintro; intro _; exact Hm1

/-- **A connection whose calls make one attempt** (persistent): grpc's connection to `addr` with one unary
interceptor, which meets the one-attempt contract (`etcdInterceptorOk1`). -/
def etcdConnOnce (conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ ic : GoFunc, grpcConn conn addr [ic] [] clientRes ∗ etcdInterceptorOk1 ic)

instance etcdConnOnce_persistent (conn : Loc) (addr : List GoString) :
    Persistent (etcdConnOnce (GF := GF) conn addr) := by
  unfold etcdConnOnce; infer_instance

/-- **An admin call's precondition on the connection `conn`**: persistent (any number of attempts), or
ordinary on a one-attempt connection (`etcdConnOnce`). -/
def adminPre (conn : Loc) (addr : List GoString) (P : IProp GF) : IProp GF :=
  iprop(□ ▷ P ∨ (▷ P ∗ etcdConnOnce conn addr))

/-- A persistent precondition is one. -/
theorem adminPre_box (conn : Loc) (addr : List GoString) (P : IProp GF) :
    (□ ▷ P : IProp GF) ⊢ adminPre conn addr P := by
  unfold adminPre
  exact BI.or_intro_l

/-- **The `*Client` `cl` makes one attempt per unary call** (persistent): its connection (the `conn` field,
`clientKVAt`'s) is a one-attempt connection to some endpoints. -/
def onceClient (cl : Loc) : IProp GF :=
  iprop(∃ (conn : Loc) (addr : List GoString),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" cl ↦□ conn ∗ etcdConnOnce conn addr)

instance onceClient_persistent (cl : Loc) : Persistent (onceClient (GF := GF) cl) := by
  unfold onceClient; infer_instance

open Iris.ProofMode in
/-- **A client configured for one attempt per call makes one attempt** (#101 item 6): its connection's gate
(`isEtcdConnG`'s one-attempt part, at its configuration) once it is ready. -/
theorem onceClient_of (cl conn : Loc) (eps : List GoString) (cfg : go_etcd_io.etcd.client.v3.Config)
    (h1 : cfg.MaxUnaryRetries' = W64 1) :
    clientKVAtS (GF := GF) cl conn ∗ isEtcdConnG cl conn eps ∗ clientReady cl conn eps ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"cfg" cl ↦□ cfg ⊢ onceClient cl := by
  iintro ⟨#HS, #HG, #Hr, #Hcfg⟩
  ihave #Hconn := isEtcdConnG_ready cl conn eps $$ [HG Hr]
  · iframe HG Hr
  ihave #Hconn' : iprop(▷ isEtcdConn (GF := GF) conn eps) $$ []
  · inext; iexact Hconn
  iunfold isEtcdConnG at HG
  icases HG with ⟨%ic, #Hg, -, -, #H1⟩
  ihave #H1' := H1 $$ %cfg Hcfg %h1
  iunfold etcdInterceptorOk1G at H1'
  ihave #Hok := H1' $$ %conn %eps Hr Hconn'
  iunfold clientKVAtS at HS
  icases HS with ⟨-, %sl, #Hc, -⟩
  unfold onceClient etcdConnOnce
  iexists conn, eps
  iframe Hc
  iexists ic
  iframe Hg Hok

end defs

end EtcdGrove
end Perennial
