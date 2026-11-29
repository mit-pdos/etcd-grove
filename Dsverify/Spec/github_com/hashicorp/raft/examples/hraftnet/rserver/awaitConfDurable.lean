/-
`rserver.awaitConfDurable`'s spec (hraft_robust R6; `rserver.go`): hraftnet's `awaitConf` for a machine that
persists the first configuration's size before acknowledging it. Both of `ServerR`'s uses, as a disjunction:
* a restart (`known ≠ 0`, the marker's size): nothing but the configuration address's protocols (`ch` and
  `persisted` unused);
* a first start (`known = 0`): `ch` a future with the caller's promise of `confOk γc ns` (as `awaitConf.spec`), and
  `persisted` a broadcast channel (`ownBroadcastChan … iprop(True)`, Perennial's idiom, at `.Unknown`) that the
  caller closes once the marker is written (`persisted_alloc`, `persisted_close` in the proof file).
An acknowledgment needs nothing (`ackProto` is `True`), so every connection whose byte is `n0` is acknowledged,
as often as the orchestrator asks. It never returns.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ConfDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Base
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
variable [π : NetProtoGS]

open github_com.hashicorp.raft.examples.hraftnet

/-- `awaitConfDurable(addr, ns, known, ch, persisted)`, for `ns` servers: listens on `addr`, accepts forever; on a
first start (`known = 0`) the first size read (`1..ns`, the drawn one: `conf_learn`) fulfills the future, then it waits for
`persisted`'s close; every connection whose byte is the size is acknowledged. It never returns. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.rserver.awaitConfDurable.spec : Prop :=
  ∀ (γc : GName) (addr : GoString) (ns : Nat) (known : w64) (ch persisted : Loc), ns < 256 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver ∗
        addrProto (Gg := hG.goose_globalGS) addr (confProto γc ns) ackProto ∗
        (⌜known ≠ W64 0⌝ ∨
          ∃ (γf : FutureNames) (γp : ChanNames), ⌜known = W64 0⌝ ∗ isFuture w64 γf ch ∗
            Fulfill γf (confOk (G := hG.goose_globalGS) γc ns) ∗
            ownBroadcastChan persisted γp iprop(True) .Unknown) }}
      (App (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.rserver.awaitConfDurable))
        (Val #addr)) (Val #(W64 (ns : Int)))) (Val #known)) (Val #ch)) (Val #persisted))
    {{ RET #(); True }}

end spec

end Perennial
