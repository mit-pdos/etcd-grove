/-
Ported from dsverify-lab examples/paxos/proof/Paxos/Proof/Deploy.lean (lab master 7a84fb35; notes/dsv-paxos.md).

The deployment's API (`netcluster.go`; stage 1 interface, frozen at `stage1-frozen`): what the
kit's adapter (`examples/paxosnet`) and the start need of `RunServer`, `NewNetCluster` and
`NetCluster.Propose`, for any deployment of `nA` acceptors, `nL` learners and `nC` clients (`PaxosNs`)
over the node addresses `addrs` (`nA + nL + nC` of them, paxos's layout: here each client is a
machine of its own, at its own address, where the lab's clients shared one client node).

* `allProtos Γ addrs`: every node address's protocols are the wire's over `msgOK Γ` (set at the
  start, persistent).
* `clientTok Γ c`: client `c`'s tokens (register once, propose once, take the receipt once).
* `is_cluster Γ addrs c cl` (persistent): `NewNetCluster`'s result on client `c`'s node; its lock holds
  `c`'s tokens until `c` has proposed.
* `Propose(c, v, waitMs)`: the client's update `opAU Γ v Q` goes in; `(w, true)` gives the
  commit's receipt `Q w`; `(_, false)` gives nothing back (the update may be committed later, by
  the acceptor step that first chooses `v`: helping).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.Agents
public import Perennial.Proof.sync

@[expose] public section

variable [Perennial.github_com.xiang90.paxos.PaxosNs]

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

namespace github_com.xiang90.paxos

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Client `c`'s node's agents, in `NewNetCluster`'s order: proposer `1001 + c`, box `3001 + c`. -/
def clientIds (c : w64) : List w64 := [W64 1001 + c, W64 3001 + c]

/-! `agentAddrs(addrs, nA, nL, nC)`'s map, loop by loop, over the node addresses `addrs` (paxos's
layout: acceptor `i + 1`'s at index `i`, learner `2001 + j`'s at `nA + j`, client `c`'s at
`nA + nL + c`). -/

/-- The map after the acceptors' loop up to `n`. -/
def accM (addrs : List GoString) : Nat → GMap w64 GoString
  | 0 => ∅
  | n + 1 => <[W64 ((n + 1 : Nat) : Int) := addrs.getD n []]> (accM addrs n)

/-- The map after the learners' loop up to `n`. -/
def lrnM (addrs : List GoString) : Nat → GMap w64 GoString
  | 0 => accM addrs nA
  | n + 1 => <[W64 (2001 + (n : Int)) := addrs.getD (nA + n) []]> (lrnM addrs n)

/-- The map after the clients' loop up to `n`. -/
def cliM (addrs : List GoString) : Nat → GMap w64 GoString
  | 0 => lrnM addrs nL
  | n + 1 => <[W64 (3001 + (n : Int)) := addrs.getD (nA + nL + n) []]>
      (<[W64 (1001 + (n : Int)) := addrs.getD (nA + nL + n) []]> (cliM addrs n))

/-- `agentAddrs(addrs, nA, nL, nC)`: every agent's node address. -/
def agentMap (addrs : List GoString) : GMap w64 GoString := cliM addrs nC

section gdefs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] 
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [π : NetProtoGS]

/-- Every node address's protocols (persistent). -/
def allProtos (Γ : Names) (addrs : List GoString) : IProp GF :=
  iprop([∗list] a ∈ addrs, addrProto a (wireProto (msgOK Γ)) noProto)

/-- Client `c`'s tokens. -/
def clientTok (Γ : Names) (c : w64) : IProp GF :=
  iprop(rtok Γ c ∗ ptok Γ (W64 1001 + c) ∗ dtok Γ c)

instance allProtos_persistent (Γ : Names) addrs : Persistent (allProtos (GF := GF) Γ addrs) := by
  unfold allProtos; infer_instance

end gdefs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- Client `c`'s node's lock invariant: which clients have proposed, and `c`'s tokens until it has. -/
def clusterLock (Γ : Names) (c : w64) (usl : GoSlice) : IProp GF :=
  iprop(∃ used : List Bool, usl ↦* used ∗ ⌜used.length = nC⌝ ∗
    if used[uint.nat c]? = some false then clientTok Γ c else True)

/-- Client `c`'s node of the deployment over the node addresses `addrs` (persistent; the deployment
module's slot). -/
def is_cluster (Γ : Names) (addrs : List GoString) (c : w64) (cl : Loc) : IProp GF :=
  iprop(∃ (nd : Loc) (asl : GoSlice) (mu : Loc) (usl : GoSlice),
    cl.[NetCluster, go!"node"] ↦□ nd ∗ cl.[NetCluster, go!"acceptors"] ↦□ asl ∗
    cl.[NetCluster, go!"mu"] ↦□ mu ∗ cl.[NetCluster, go!"used"] ↦□ usl ∗
    asl ↦*□ accIds ∗ isPaxos Γ ∗ is_node nd (msgOK Γ) (agentMap addrs) (clientIds c) ∗
    (∃ γm, sync.isMutex γm mu (clusterLock Γ c usl)))

instance is_cluster_persistent (Γ : Names) addrs (c : w64) (cl : Loc) :
    Persistent (is_cluster (GF := GF) Γ addrs c cl) := by
  unfold is_cluster isPaxos; infer_instance

end defs

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : paxos.Assumptions]
  [sync.Assumptions]

local notation "pkg" => pkg_id.github_com.xiang90.paxos

/-- `RunServer(addrs, me, nA, nL, nC)` on server node `me` (`1 .. nA + nL`: acceptor `me` for
`me ≤ nA`, else learner `2001 + me - nA - 1`), over the node addresses `addrs`: never returns. -/
abbrev RunServer.spec : Prop :=
  ∀ (Γ : Names) (sl : GoSlice) (addrs : List GoString) (me : w64),
  addrs.length = nA + nL + nC → 1 ≤ uint.nat me ∧ uint.nat me ≤ nA + nL →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isPaxos Γ ∗ sl ↦*□ addrs ∗ allProtos Γ addrs ∗
      (if uint.nat me ≤ nA then stOwn Γ me AccState.init else True) }}
    (App (App (App (App (App (Val (@! RunServer)) (Val #sl)) (Val #me)) (Val #(W64 (nA : Int))))
      (Val #(W64 (nL : Int)))) (Val #(W64 (nC : Int))))
  {{ RET #(); False }}

/-- `NewNetCluster(addrs, c, nA, nL, nC)` on client `c`'s node (`c < nC`), over the node
addresses `addrs`. -/
abbrev NewNetCluster.spec : Prop :=
  ∀ (Γ : Names) (sl : GoSlice) (addrs : List GoString) (c : w64),
  addrs.length = nA + nL + nC → uint.nat c < nC →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isPaxos Γ ∗ sl ↦*□ addrs ∗ allProtos Γ addrs ∗
      clientTok Γ c }}
    (App (App (App (App (App (Val (@! NewNetCluster)) (Val #sl)) (Val #c)) (Val #(W64 (nA : Int))))
      (Val #(W64 (nL : Int)))) (Val #(W64 (nC : Int))))
  {{ (cl : Loc), RET #cl; is_cluster Γ addrs c cl }}

/-- `cl.Propose(c, v, waitMs)` on client `c`'s node: the client's update goes in; an answer
`(w, true)` gives its receipt for `w`, `(_, false)` (an unknown outcome) nothing. -/
abbrev NetCluster.Propose.spec : Prop :=
  ∀ (Γ : Names) (addrs : List GoString) (clp : Loc) (c waitMs : w64) (v : GoString)
    (Q : GoString → IProp GF),
  uint.nat c < nC → (v.length : Int) < 2 ^ 48 →
  ⊢ isPkgInit (PROP := IProp GF) pkg -∗ is_cluster Γ addrs c clp -∗ opAU Γ v Q -∗
    WP (App (App (App (Val (clp @!! go.GoType.PointerType NetCluster.ty @!! go!"Propose"))
        (Val #c)) (Val #v)) (Val #waitMs))
      {{ r, (∃ w : GoString, ⌜r = PairV #w #true ∧ (w.length : Int) < 2 ^ 48⌝ ∗ Q w) ∨
            ⌜∃ x : GoString, r = PairV #x #false⌝ }}

end specs

end github_com.xiang90.paxos

end Perennial
