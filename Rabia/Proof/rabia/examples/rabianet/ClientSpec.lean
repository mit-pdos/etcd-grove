/-
(Ported from dsverify-lab `examples/rabia/proof/Proof/rabia/examples/rabianet/Spec.lean`, run
`rabia-r1wake-1`, onto our driver (`rabianet.go`, on `examples/lib/remote`) and `Net/`; was
`Kit.lean`.)

rabia's driver: the shared definitions and the specs of its configuration protocol and client side
(`ConfProof.lean`, `ClientProof.lean`; the porcupine model, codec and generator are
`ModelSpecs.lean`'s), over the well-formed deployment the proof is about (`RbCfg`):

* **The configuration** (`confV cf`, the Go `Conf` of a configuration): the orchestrator's `Orch`
  chooses one (`choose(ns)`), records it (`setCfg`, from `orchCore`'s key set) and sends it to every
  client machine's and every server's configuration address (`Configure`, `sendConf`: `cfgP`);
  `waitConf(addr, ns)` (`awaitConf` in a routine of its own, answering every configuration for `ns`
  servers it reads) returns the recorded one (`cfgIs`). `configure(peers, conf, nc)` sets Rabia's
  `config.Conf` from `Conf`'s points-to, which a machine claims once with its package state
  (`Core/PkgState.lean`'s `confClaim`).
* **A client machine's system** `is_sys γ c l` (persistent): the `*Sys` at `l` (`mkClient`'s), its
  endpoint `t` with client `c`'s channels, the shared state, the recorded configuration and `Conf`
  configured at it, and the mutex `mu` that guards the endpoint's mutable state (`clientAt`: the next
  sequence number, the send channel's producer token, client `c`'s key set). The lab kept that
  state in an invariant opened by the harness's exclusive client token; remote's `ServeClient` hands
  its `newClient` nothing (a one-shot WP, which could take exclusive state), so `Op` locks `mu`
  (notes/dsv-rabia.md).
* `Op` (`op1` under the lock): a sequence number below the budget `SeqBudget = opBudget`
  registers the request with the caller's update `opAU` and sends it; the reply with that number
  answers the update's output (`kvOutV`); a timeout, or a sequence number past the budget, answers
  `Out{Unknown: true}`.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.GhostAux
public import Rabia.Proof.rabia.examples.rabianet.Base
public import Rabia.Proof.rabia.examples.rabianet.DeployRepr
public import Rabia.Proof.rabia.internal.tcp.Spec
public import Rabia.Proof.rabia.internal.config.Spec
public import Rabia.Proof.rabia.Core.PkgState
public import Rabia.GeneratedProof.rabia.examples.rabianet
public import Perennial.Proof.sync.Base
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Defs

@[expose] public section

variable [Perennial.rabia.RbCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

/-- The driver's `Conf` value of a configuration. -/
def confV [GooseExts] (cf : RCfg) : _root_.Perennial.rabia.examples.rabianet.Conf :=
  ⟨W64 cf.n, W64 cf.f, W64 cf.batch, W64 cf.bms, W64 cf.blocks⟩

instance Conf.countable [GooseExts] : Pos.Countable _root_.Perennial.rabia.examples.rabianet.Conf :=
  countableOfLeftInverse (B := w64 × w64 × w64 × w64 × w64)
    (fun c => (c.N', c.F', c.Batch', c.BatchMs', c.Blocks'))
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩)
    (fun _ => rfl)

/-- An input as the driver's Go `In`. -/
def kvInV [GooseExts] : KvInput GoString GoString → In
  | .put k v => ⟨true, k, v⟩
  | .get k => ⟨false, k, []⟩

/-- An output as the driver's Go `Out` (a found value is never empty: puts' values are not). -/
def kvOutV [GooseExts] : KvOutput GoString → Out
  | .done => ⟨false, true, false, []⟩
  | .got none => ⟨false, false, false, []⟩
  | .got (some v) => ⟨false, false, true, v⟩

/-- The unknown output. -/
def unkOutV [GooseExts] : Out := ⟨true, false, false, []⟩

/-- An output `Op` answers: a found value is not empty, and nine bytes more than it fit a Go
string's length (it is the reply string's tail past `"1" + key`). -/
def outOk : KvOutput GoString → Prop
  | .got (some v) => v ≠ [] ∧ v.length + 9 < 2 ^ 63
  | _ => True

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]

/-- What `awaitConf` sends on its channel: the recorded configuration. -/
def confChanP (γ : Names) (v : _root_.Perennial.rabia.examples.rabianet.Conf) : IProp GF :=
  iprop(∃ cf : RCfg, ⌜v = confV cf⌝ ∗ cfgIs γ.rab cf)

/-- Client `c`'s endpoint state, `mu`'s lock invariant (the `*Sys` at `l`, the endpoint's channel
names `e`): the next sequence number `n` (within the budget), the send channel's producer token
(`n` requests sent), client `c`'s key set (its requests below `n`), and remote's count of the calls
served at its serve address (`n`: each `Op` takes one sequence number, with its call's unit; the
units, 24 per client, bound `n` within `opBudget`). -/
def clientAt [ρ : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] (γ : Names) (c : Nat) (l : Loc) (e : ClNames) : IProp GF :=
  iprop(∃ (n : Nat) (sent : List Command) (K : List FKey),
    ⌜sent.length = n ∧ n ≤ opBudget ∧ ∀ m, FKey.reg (c, m) ∈ K → m < n⌝ ∗
    structFieldRef Sys go!"next" l ↦ (W32 n) ∗ spscProducer e.send sent ∗
    keysOf γ.rab (.cli c) K ∗ _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.budUsed (Gg := hG.goose_globalGS) (cliAddr c) n)

/-- Client machine `c`'s system (see the file header; persistent). -/
def is_sys [ρ : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] (γ : Names) (c : Nat) (l : Loc) : IProp GF :=
  iprop(⌜ρ.bud (cliAddr c) = some 24⌝ ∗ ∃ (t mu : Loc) (e : ClNames) (cf : RCfg),
    structFieldRef Sys go!"t" l ↦□ t ∗ structFieldRef Sys go!"mu" l ↦□ mu ∗
    clientChans γ c e t ∗ shared γ ∗ cfgIs γ.rab cf ∗ confRO cf ∗
    (∃ γm, sync.isMutex γm mu (clientAt γ c l e)))

instance is_sys_persistent [_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] (γ : Names) (c : Nat) (l : Loc) :
    Persistent (is_sys (GF := GF) γ c l) := by
  unfold is_sys; infer_instance

end defs

/-! ## The specs -/

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]

local notation "kpkg" => pkg_id.rabia.examples.rabianet

/-- `configure(ps, conf, nc)` in configuration `cf` (`ps` the servers' network addresses, `nc` the
number of clients), from `Conf`'s points-to (a machine claims it once, `confClaim`): `Conf`
configured at `cf`. -/
abbrev configure.spec : Prop :=
  ∀ (ps : GoSlice) (cf : RCfg),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ ⌜cf.Ok⌝ ∗
        (globalAddr rabia.internal.config.Conf ↦ (zeroValDef : rabia.internal.config.Config)) ∗
        ps ↦*□ peerStrs cf }}
      (App (App (App (Val (@! rabia.examples.rabianet.configure)) (Val #ps)) (Val #(confV cf)))
        (Val #(W64 nC)))
    {{ RET #(); confRO cf }}

/-- `awaitConf(a, ns, ch)` at a configuration address `a`, for the deployment's number of servers:
every configuration it sends on `ch` is the recorded one. It never returns. -/
abbrev awaitConf.spec : Prop :=
  ∀ (γ : Names) (a : GoString) (ch : GoChan) (γch : ChanNames),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ addrProto (Gg := hG.goose_globalGS) a (cfgP γ) cfgQ ∗
        isChanBag γch ch (confChanP γ) }}
      (App (App (App (Val (@! rabia.examples.rabianet.awaitConf)) (Val #a)) (Val #(W64 maxS)))
        (Val #ch))
    {{ RET #(); False }}

/-- `waitConf(a, ns)` at a configuration address `a`, for the deployment's number of servers: the
recorded configuration. -/
abbrev waitConf.spec : Prop :=
  ∀ (γ : Names) (a : GoString),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ addrProto (Gg := hG.goose_globalGS) a (cfgP γ) cfgQ }}
      (App (App (Val (@! rabia.examples.rabianet.waitConf)) (Val #a)) (Val #(W64 maxS)))
    {{ (v : _root_.Perennial.rabia.examples.rabianet.Conf), RET #v;
        ∃ cf : RCfg, ⌜v = confV cf⌝ ∗ cfgIs γ.rab cf }}

/-- `Configure(d, conf)` on the orchestrator, of the recorded configuration `cf`: it sends it to
every client machine and every server of `d` and returns once each acknowledged it. -/
abbrev Configure.spec : Prop :=
  ∀ (γ : Names) (v : rabia.examples.rabianet.Deployment) (cf : RCfg),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v RbCfg.cfgD ∗ shared γ ∗
        cfgIs γ.rab cf }}
      (App (App (Val (@! rabia.examples.rabianet.Configure)) (Val #v)) (Val #(confV cf)))
    {{ RET #(); True }}

/-- `mkClient(d, conf, c)` on client machine `c` in the recorded configuration `cf`, from its share
and its package state (with which it claims `Conf`): client `c`'s system. -/
abbrev mkClient.spec [ρ : _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] : Prop :=
  ∀ (γ : Names) (v : rabia.examples.rabianet.Deployment) (cf : RCfg) (c : Nat)
    (σ : GMap GoString Bool), c < nC → ρ.bud (cliAddr c) = some 24 →
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v RbCfg.cfgD ∗ cfgIs γ.rab cf ∗
        cliCore γ c ∗ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }}
      (App (App (App (Val (@! rabia.examples.rabianet.mkClient)) (Val #v)) (Val #(confV cf)))
        (Val #(W64 c)))
    {{ (l : Loc), RET #l; is_sys γ c l }}

/-- `Op(x, c, in)`, client `c`'s operation on its system, with the caller's update `opAU` of an
input the workload makes: the update's output and its postcondition, or the unknown output (the
update then may or may not have been fired: the request may take effect later). -/
abbrev Op.spec [_root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] : Prop :=
  ∀ (γ : Names) (c : Nat) (l : Loc) (i : KvInput GoString GoString) (Q : OpQ GF),
    c < nC → inputOk i →
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ is_sys γ c l ∗ opAU γ.rab i Q ∗
        _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.lib.remote.budUnit (Gg := hG.goose_globalGS) (cliAddr c) }}
      (App (App (App (Val (@! rabia.examples.rabianet.Op)) (Val #l)) (Val #(W64 c)))
        (Val #(kvInV i)))
    {{ (o : Out), RET #o; ⌜o = unkOutV⌝ ∨
        ∃ σ σ' out, ⌜o = kvOutV out ∧ (kv GoString GoString).step σ i σ' out ∧ outOk out⌝ ∗
          Q σ σ' out }}

end spec

end Perennial.rabia.examples.rabianet
