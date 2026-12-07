/-
The definitions, specs and lemmas of the orchestrator's parts that their proofs do not need (split
out for the import tiers, CLAUDE.md "Import tiers": its importers that are not linking modules
import this module, and see no proof): `swiftnet.go`'s `choose(n)`, `plan(conf, nc)`, `mine`,
`Conf.encode`, `Conf.String` (proved in `OrchParts.lean`), `configure(d, conf, cs)` (`OrchNew.lean`)
and `serveAddrs(d)`, over the deployment (`SwCfg`).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Interface
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import Perennial.Proof.fmt
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.DeployRepr

-- PORT: lab imports dropped: Harness.Proof.math.rand

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace orch

/-- The Go value of a configuration. -/
def confV (c : Conf) : examples.swiftnet.Conf :=
  ⟨W64 c.n, W64 c.fastRead, W64 c.pool, W64 c.desc⟩

/-- A planned change as a client node gets it (its `Client` is not on the wire). -/
def toChange (ch : examples.swiftnet.change) : Change := ⟨uint.nat ch.Node', uint.nat ch.After'⟩

/-- `plan`'s changes: made by one of the deployment's clients (`Client < len(d.Clients)`), valid for
the configuration. -/
def planOk [SwCfg] (c : Conf) (ch : examples.swiftnet.change) : Prop :=
  uint.nat ch.Client' < nClients ∧ (toChange ch).valid c

/-- `mine(cs, c)`: the changes of client `c`. -/
def mineL (cs : List examples.swiftnet.change) (c : w64) : List examples.swiftnet.change :=
  cs.filter (fun ch => decide (ch.Client' = c))

/-- The changes a client node gets are valid (`decode`'s check). -/
theorem mineL_ok [SwCfg] (c : Conf) (cs : List examples.swiftnet.change) (cl : w64)
    (hl : cs.length ≤ maxChanges) (hok : ∀ ch ∈ cs, planOk c ch) :
    c.changesOk ((mineL cs cl).map toChange) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_map, mineL]
    exact Nat.le_trans (List.length_filter_le _ _) hl
  · intro ch hch
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hch
    exact (hok x (List.mem_filter.1 hx).1).2

theorem confV_nat (a b c d : w64) :
    confV ⟨uint.nat a, uint.nat b, uint.nat c, uint.nat d⟩ = ⟨a, b, c, d⟩ := by
  simp only [confV, examples.swiftnet.Conf.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> word

section specs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [examples.swiftnet.Assumptions]

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

/-- `choose(n)`, `n` the deployment's number of replicas (1 to 34): a valid configuration of `n`
replicas (any: `math/rand`'s model). -/
abbrev choose.spec : Prop :=
  ∀ (n : w64), 1 ≤ uint.nat n → uint.nat n ≤ 34 →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg }}
    (App (Val (@! examples.swiftnet.choose)) (Val #n))
  {{ (c : Conf), RET #(confV c); ⌜c.valid ∧ c.n = uint.nat n⌝ }}

/-- `plan(conf, nc)`, `nc` the deployment's number of clients: one or two leader changes, each by
one of the clients at one of the configuration's replicas, after 1..7 operations. -/
abbrev plan.spec : Prop :=
  ∀ (c : Conf), c.valid →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg }}
    (App (App (Val (@! examples.swiftnet.plan)) (Val #(confV c))) (Val #(W64 (nClients : Int))))
  {{ (sl : GoSlice) (cs : List examples.swiftnet.change), RET #sl;
      sl ↦* cs ∗ ⌜cs.length ≤ maxChanges ∧ ∀ ch ∈ cs, planOk c ch⌝ }}

/-- `mine(cs, c)`. -/
abbrev mine.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (cs : List examples.swiftnet.change) (c : w64),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ sl ↦*{dq} cs }}
    (App (App (Val (@! examples.swiftnet.mine)) (Val #sl)) (Val #c))
  {{ (m : GoSlice), RET #m; m ↦* mineL cs c ∗ sl ↦*{dq} cs }}

/-- `conf.encode(cs)` (through the pointer `p` to a configuration): the nine bytes. -/
abbrev Conf.encode.spec : Prop :=
  ∀ (p : Loc) (c : Conf) (dq : DFrac) (sl : GoSlice) (dq' : DFrac)
    (cs : List examples.swiftnet.change), c.valid → cs.length ≤ maxChanges →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ p ↦{dq} confV c ∗ sl ↦*{dq'} cs }}
    (App (Val (p @!! go.GoType.PointerType examples.swiftnet.Conf.ty @!! go!"encode"))
      (Val #sl))
  {{ (b : GoSlice), RET #b; b ↦* c.encodeC (cs.map toChange) ∗ p ↦{dq} confV c ∗
      sl ↦*{dq'} cs }}

/-- `conf.String()` (through the pointer `p`): some string. -/
abbrev Conf.String.spec : Prop :=
  ∀ (p : Loc) (v : examples.swiftnet.Conf) (dq : DFrac),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ p ↦{dq} v }}
    (App (Val (p @!! go.GoType.PointerType examples.swiftnet.Conf.ty @!! go!"String"))
      (Val #()))
  {{ (s : GoString), RET #s; p ↦{dq} v }}

/-- `serveAddrs(d)` of the deployment `d` holds: a new slice of the clients' serve addresses
(`remote.Check`'s, client `c`'s at `c`). -/
abbrev serveAddrs.spec : Prop :=
  ∀ (v : examples.swiftnet.Deployment),
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD }}
    (App (Val (@! examples.swiftnet.serveAddrs)) (Val #v))
  {{ (sl : GoSlice), RET #sl; sl ↦* clientAddrs }}

/-- `configure(d, conf, cs)` on the deployment `d` holds, the configuration `c` written
(`conf.is`, of the deployment's `N` replicas) and the planned changes `cs`: every server and every
client machine acknowledged; the replicas' and the clients' registrations. -/
abbrev configure.spec (γ : SwiftNames netDistGF) : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (csl : GoSlice) (c : Conf)
    (cs : List examples.swiftnet.change),
  c.valid → c.n = nReplicas → cs.length ≤ maxChanges → (∀ ch ∈ cs, planOk c ch) →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      csl ↦* cs ∗ conf.is γ c ∗ confEnv γ }}
    (App (App (App (Val (@! examples.swiftnet.configure)) (Val #v)) (Val #(confV c)))
      (Val #csl))
  {{ RET #(); sp.allPredsReg γ.sp γ.conf }}

end specs

section proofs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [examples.swiftnet.Assumptions]

set_option goose.wp.extras true

/-- The configuration's encoding after `i` of the changes `cs` are written. -/
def encPart (c : Conf) (cs : List Change) (i : Nat) : List w8 :=
  [W8 c.n, W8 c.fastRead, W8 c.pool, W8 c.desc, W8 cs.length] ++
    (List.range maxChanges).flatMap (fun j =>
      match (if j < i then cs[j]? else none) with
      | some ch => [W8 ch.node, W8 ch.after]
      | none => [W8 0, W8 0])

theorem encPart_done (c : Conf) (cs : List Change) (i : Nat) (h : cs.length ≤ i) :
    encPart c cs i = c.encodeC cs := by
  unfold encPart Conf.encodeC
  congr 2
  funext j
  by_cases hj : j < i
  · rw [if_pos hj]; cases cs[j]? <;> rfl
  · rw [if_neg hj, List.getElem?_eq_none (by omega : cs.length ≤ j)]

theorem encPart_length (c : Conf) (cs : List Change) (i : Nat) : (encPart c cs i).length = 9 := by
  unfold encPart
  simp only [maxChanges, show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.append_nil]
  split <;> split <;> simp

theorem encPart_step (c : Conf) (cs : List Change) (i : Nat) (ch : Change)
    (hi : i < maxChanges) (hch : cs[i]? = some ch) :
    ((encPart c cs i).set (5 + 2 * i) (W8 ch.node)).set (6 + 2 * i) (W8 ch.after) =
      encPart c cs (i + 1) := by
  unfold maxChanges at hi
  unfold encPart
  simp only [maxChanges]
  rw [show List.range 2 = [0, 1] from rfl]
  match i, hi with
  | 0, _ => simp [hch]
  | 1, _ =>
    cases h0 : cs[0]? <;> simp [hch, h0]

theorem W8_W64 (m : Nat) (hm : m < 2 ^ 32) : W8 (uint.Z (W64 (m : Int))) = W8 (m : Int) := by
  word

theorem W8_uint (x : w64) : W8 (uint.nat x : Int) = W8 (uint.Z x) := by
  congr 1

end proofs

end orch

end Perennial.github_com.imdea_software.swiftpaxos
