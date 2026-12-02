/- Lean-first (no Rocq counterpart). The part `EpaxosStar/`'s own (h130's restructuring, plan §12.8): the
class is over `DeployDefs.lean`'s record `epaxos_dist.Deploy`, not the statement's `Deployment`, so that
nothing below the driver imports the statement; the instance `EpBound` (`Model/Bound.lean`: `3 ≤ n ≤ 7`)
follows from `WF` (`EpCfg.epBound`); `epNOf` gives the code's `e` (`fastFailuresFor`'s default:
`min f ((n - f + 1) / 2)`).

# epaxos's deployment, as the protocol proofs see it: the class `EpCfg`

The proofs of the master, the replicas, the registration exchange and the driver are about one
well-formed deployment (`EpCfg.cfgD`, `EpCfg.cfgWF`), the one the programs were given (the top
level makes the instance from `d`, `TopLevelRobustness.lean`). Under the names the kit's fixed
lists had (`Addrs.lean`, until 2026-12-01: `127.0.0.1:7501..7506`, the net/rpc ports 8502..8506, ten
clients at `127.0.0.1:7511..7520`), so that the proofs read the same:

* `serverAddrs` (the master's, then the replicas'), `replicaAddrs`, `masterAddr`; replica node `k`
  (`k ∈ replicaNodes` = 2..N+1, server `k`: the kit's numbering, kept) is `peerAddrOf k`, the
  replica `k - 2` of the deployment, registering `(replicaIp k, portOf k)` (Go's `host`, `port`);
  its net/rpc address `rpcAddrOf k` (Go's `RPCAddr`, as the master forms it: `Sprintf("%s:%d", ip,
  port+1000)`); the clients' serve addresses `epClientAddrs`;
* the master's port `masterPort` (Go's `port(d.Master)`) and its wildcard listener `masterLis`
  (`":port"`, `master.Run`'s `Sprintf(":%d", port)`);
* the facts the fixed lists gave by computation, from `Deploy.WF`: validity, distinctness, the
  shape `ip ++ ":" ++ decimal port`, the wildcard taking no other address.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrFacts
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Bound

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

namespace github_com.imdea_software.swiftpaxos_epaxos

open Net

/-- **The deployment the proofs are about**: well formed (Go's `WellFormed` returned true). -/
class EpCfg where
  cfgD : epaxos_dist.Deploy
  cfgWF : cfgD.WF
  /-- The model's replica count is the deployment's. -/
  cfg_n : cfgD.replicas.length = model.nR
  /-- The model's `f` is the deployment's `F = (N - 1) / 2` (what `epaxos.New` is given). -/
  cfg_f : model.fR = (cfgD.replicas.length - 1) / 2

/-- The replica nodes (server `k`, replica `k - 2` of the deployment: the kit's numbering). -/
def replicaNodes : List Nat := (List.range model.nR).map (· + 2)

theorem mem_replicaNodes {k : Nat} : k ∈ replicaNodes ↔ 2 ≤ k ∧ k ≤ model.nR + 1 := by
  simp only [replicaNodes, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨k - 2, by omega, by omega⟩

theorem replicaNodes_nodup : replicaNodes.Nodup :=
  List.Pairwise.map _ (fun _ _ h e => h (Nat.add_right_cancel e)) List.nodup_range

theorem replicaNodes_length : replicaNodes.length = model.nR := by simp [replicaNodes]

/-- The replica count of a well-formed deployment: `N = d.replicas.length` (odd, 3 to 7),
`F = (N - 1) / 2`, `E = min F ((N - F + 1) / 2)` (Go's `configureQuorums` with the default fast quorum). -/
@[reducible] def epNOf (d : epaxos_dist.Deploy) (h : d.WF) : model.EpN where
  n := d.replicas.length
  f := (d.replicas.length - 1) / 2
  e := min ((d.replicas.length - 1) / 2) ((d.replicas.length - (d.replicas.length - 1) / 2 + 1) / 2)
  n_ge_f := by have := h.nr_odd; simp only [epaxos_dist.Deploy.nr] at this; omega
  n_ge_e := by have := h.nr_odd; simp only [epaxos_dist.Deploy.nr] at this; omega
  e_le_f := Nat.min_le_left _ _

section cfg
variable [EpCfg]

/-- **The code's bound on the replica count** (`Model/Bound.lean`) holds of the deployment's. -/
theorem EpCfg.epBound : model.EpBound where
  n_ge := by
    have h := EpCfg.cfgWF.nr_ge; have e := EpCfg.cfg_n
    simp only [epaxos_dist.Deploy.nr, epaxos_dist.minReplicas] at h
    rw [model.nR_unfold] at e; omega
  n_le := by
    have h := EpCfg.cfgWF.nr_le; have e := EpCfg.cfg_n
    simp only [epaxos_dist.Deploy.nr, epaxos_dist.maxReplicas] at h
    rw [model.nR_unfold] at e; omega
  n_odd := by
    have h := EpCfg.cfgWF.nr_odd; have e := EpCfg.cfg_n; have ef := EpCfg.cfg_f
    simp only [epaxos_dist.Deploy.nr] at h
    rw [model.nR_unfold] at e; rw [model.fR_unfold] at ef; omega

instance (priority := low) EpCfg.instEpBound : model.EpBound := EpCfg.epBound

/-- The servers' addresses: the master's (server 1), then the replicas' (server `2 + i`). -/
def serverAddrs : List GoString := EpCfg.cfgD.master :: EpCfg.cfgD.replicas

/-- The replicas' peer/client addresses. -/
def replicaAddrs : List GoString := serverAddrs.drop 1

/-- The master's address (server 1's). -/
def masterAddr : GoString := EpCfg.cfgD.master

/-- Replica node `k`'s peer/client address (`serverAddrs[k - 1]`): what it registers with the
master and what its peers and clients dial. -/
def peerAddrOf (k : Nat) : GoString := serverAddrs.getD (k - 1) []

/-- Replica node `k`'s IP (Go's `host(a)`). -/
def replicaIp (k : Nat) : GoString := epaxos_dist.hostOf (peerAddrOf k)

/-- Replica node `k`'s port (Go's `int(port(a))`), as the driver passes it to `register`. -/
def portOf (k : Nat) : w64 := W64 (epaxos_dist.portNat (peerAddrOf k) : Int)

/-- Replica node `k`'s net/rpc address, as the master forms it (`Sprintf("%s:%d", ip, port+1000)`). -/
def rpcAddrOf (k : Nat) : GoString :=
  replicaIp k ++ go!":" ++ fmt.decimal (sint.Z (portOf k + W64 1000))

/-- The replicas' net/rpc addresses. -/
def replicaRpcAddrs : List GoString := replicaNodes.map rpcAddrOf

/-- The master's port (Go's `int(port(d.Master))`, what `master.New` gets). -/
def masterPort : w64 := W64 (epaxos_dist.portNat masterAddr : Int)

/-- The master's wildcard listener (`master.Run`'s `Sprintf(":%d", port)`). -/
def masterLis : GoString := go!":" ++ fmt.decimal (sint.Z masterPort)

/-! ## From `WF` -/

theorem cfg_nr : EpCfg.cfgD.replicas.length = model.nR := EpCfg.cfg_n

theorem serverAddrs_length : serverAddrs.length = model.nR + 1 := by
  simp [serverAddrs, cfg_nr]

theorem replicaAddrs_eq_cfg : replicaAddrs = EpCfg.cfgD.replicas := by
  simp [replicaAddrs, serverAddrs]

theorem peerAddrOf_get {k : Nat} (hk : k ∈ replicaNodes) :
    EpCfg.cfgD.replicas[k - 2]? = some (peerAddrOf k) := by
  have h := mem_replicaNodes.1 hk
  have hl := cfg_nr
  unfold peerAddrOf serverAddrs
  rw [show k - 1 = (k - 2) + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k - 2 < EpCfg.cfgD.replicas.length by omega)]
  rfl

theorem peerAddrOf_mem {k : Nat} (hk : k ∈ replicaNodes) : peerAddrOf k ∈ EpCfg.cfgD.replicas :=
  List.mem_of_getElem? (peerAddrOf_get hk)

theorem peerAddrOf_all {k : Nat} (hk : k ∈ replicaNodes) :
    peerAddrOf k ∈ EpCfg.cfgD.allAddrs :=
  EpCfg.cfgD.addrs_sub _ (EpCfg.cfgD.mem_addrs_replica (peerAddrOf_mem hk))

theorem masterAddr_all : masterAddr ∈ EpCfg.cfgD.allAddrs :=
  EpCfg.cfgD.addrs_sub _ EpCfg.cfgD.mem_addrs_master

theorem peerAddrOf_ok {k : Nat} (hk : k ∈ replicaNodes) : addrOk (peerAddrOf k) = true :=
  EpCfg.cfgWF.ok _ (peerAddrOf_all hk)

theorem masterAddr_ok : addrOk masterAddr = true :=
  EpCfg.cfgWF.ok _ masterAddr_all

theorem serverAddrs_peer {k : Nat} (hk : k ∈ replicaNodes) :
    serverAddrs[k - 1]? = some (peerAddrOf k) := by
  have h := mem_replicaNodes.1 hk
  have hl := serverAddrs_length
  unfold peerAddrOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k - 1 < serverAddrs.length by omega)]
  rfl

theorem masterAddr_server : serverAddrs[0]? = some masterAddr := rfl

/-- The replicas in the kit's order: node `k` at `k - 2`. -/
theorem replicaAddrs_eq : replicaAddrs = replicaNodes.map peerAddrOf := by
  rw [replicaAddrs_eq_cfg]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i model.nR with hi | hi
  · have hk : i + 2 ∈ replicaNodes := mem_replicaNodes.2 ⟨by omega, by omega⟩
    have := peerAddrOf_get hk
    rw [show i + 2 - 2 = i by omega] at this
    rw [this, List.getElem?_map]
    simp only [replicaNodes, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  · rw [List.getElem?_eq_none (by rw [cfg_nr]; omega), List.getElem?_eq_none (by simp [replicaNodes]; omega)]

theorem portOf_bounds {k : Nat} (hk : k ∈ replicaNodes) :
    1 ≤ epaxos_dist.portNat (peerAddrOf k) ∧ epaxos_dist.portNat (peerAddrOf k) ≤ 65535 :=
  epaxos_dist.portNat_le (peerAddrOf_ok hk)

theorem sint_portOf {k : Nat} (hk : k ∈ replicaNodes) :
    sint.Z (portOf k) = epaxos_dist.portNat (peerAddrOf k) := by
  have := portOf_bounds hk
  unfold portOf; word

theorem sint_portOf_rpc {k : Nat} (hk : k ∈ replicaNodes) :
    sint.Z (portOf k + W64 1000) = epaxos_dist.portNat (peerAddrOf k) + 1000 := by
  have := portOf_bounds hk
  unfold portOf; word

/-- What `Register` formats (`fmt.Sprintf("%s:%d", Addr, Port)`) for node `k`'s arguments is its
peer address. -/
theorem peerAddrOf_fmt {k : Nat} (hk : k ∈ replicaNodes) :
    peerAddrOf k = replicaIp k ++ go!":" ++ fmt.decimal (sint.Z (portOf k)) :=
  (epaxos_dist.sprintf_hostPort_sint (peerAddrOf_ok hk)).symm

/-- Replica node `k`'s net/rpc address is the driver's `RPCAddr` of its address. -/
theorem rpcAddrOf_eq_dist {k : Nat} (hk : k ∈ replicaNodes) :
    rpcAddrOf k = epaxos_dist.rpcAddrOf (peerAddrOf k) := by
  unfold rpcAddrOf epaxos_dist.rpcAddrOf replicaIp
  rw [sint_portOf_rpc hk, show ((epaxos_dist.portNat (peerAddrOf k) : Int) + 1000) =
    ((epaxos_dist.portNat (peerAddrOf k) + epaxos_dist.rpcOff : Nat) : Int) by simp [epaxos_dist.rpcOff],
    fmt.decimal_natCast]

theorem rpcAddrOf_all {k : Nat} (hk : k ∈ replicaNodes) : rpcAddrOf k ∈ EpCfg.cfgD.allAddrs := by
  rw [rpcAddrOf_eq_dist hk]
  exact EpCfg.cfgD.rpcAddrs_sub _ (List.mem_map_of_mem (peerAddrOf_mem hk))

theorem rpcAddrOf_ok {k : Nat} (hk : k ∈ replicaNodes) : addrOk (rpcAddrOf k) = true :=
  EpCfg.cfgWF.ok _ (rpcAddrOf_all hk)

theorem rpcAddrOf_mem {k : Nat} (hk : k ∈ replicaNodes) : rpcAddrOf k ∈ replicaRpcAddrs :=
  List.mem_map_of_mem hk

theorem replicaRpcAddrs_all : ∀ a ∈ replicaRpcAddrs, a ∈ EpCfg.cfgD.allAddrs := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  exact rpcAddrOf_all hk

theorem replicaRpcAddrs_ok : ∀ a ∈ replicaRpcAddrs, addrOk a = true :=
  fun a ha => EpCfg.cfgWF.ok _ (replicaRpcAddrs_all a ha)

theorem replicaAddrs_all : ∀ a ∈ replicaAddrs, a ∈ EpCfg.cfgD.allAddrs := by
  intro a ha
  rw [replicaAddrs_eq_cfg] at ha
  exact EpCfg.cfgD.addrs_sub _ (EpCfg.cfgD.mem_addrs_replica ha)

theorem replicaAddrs_ok : ∀ a ∈ replicaAddrs, addrOk a = true :=
  fun a ha => EpCfg.cfgWF.ok _ (replicaAddrs_all a ha)

/-- Replica node `k`'s IP is short (a valid address has at most 21 bytes). -/
theorem replicaIp_length {k : Nat} (hk : k ∈ replicaNodes) : (replicaIp k).length ≤ 21 := by
  have h := Net.addrOk_length (peerAddrOf_ok hk)
  have hs := (epaxos_dist.addrOk_shape (peerAddrOf_ok hk)).1
  unfold replicaIp
  have : (peerAddrOf k).length = (epaxos_dist.hostOf (peerAddrOf k)).length + 1 +
      (fmt.decimalNat (epaxos_dist.portNat (peerAddrOf k))).length := by
    conv => lhs; rw [hs]
    simp; omega
  omega

/-! ## Distinctness -/

theorem allAddrs_nodup : EpCfg.cfgD.allAddrs.Nodup := EpCfg.cfgWF.nodup

theorem replicas_nodup : EpCfg.cfgD.replicas.Nodup := by
  have := allAddrs_nodup
  unfold epaxos_dist.Deploy.allAddrs epaxos_dist.Deploy.addrs at this
  exact ((List.nodup_cons.1 (List.nodup_append.1 this).1).2 |> List.nodup_append.1).1

theorem replicaAddrs_nodup : replicaAddrs.Nodup := by
  rw [replicaAddrs_eq_cfg]; exact replicas_nodup

/-- Two replica nodes with one address are one node. -/
theorem peerAddrOf_inj (k k' : Nat) (hk : k ∈ replicaNodes) (hk' : k' ∈ replicaNodes)
    (h : peerAddrOf k = peerAddrOf k') : k = k' := by
  have hn := replicas_nodup
  have g := peerAddrOf_get hk
  have g' := peerAddrOf_get hk'
  rw [h] at g
  have a := mem_replicaNodes.1 hk
  have b := mem_replicaNodes.1 hk'
  have := (hn.getElem?_inj (show k - 2 < EpCfg.cfgD.replicas.length by rw [cfg_nr]; omega)).1
    (g.trans g'.symm)
  omega

/-- The master's address is no replica's net/rpc address. -/
theorem masterAddr_not_replicaRpc : masterAddr ∉ replicaRpcAddrs := by
  intro hm
  obtain ⟨k, hk, he⟩ := List.mem_map.1 hm
  rw [rpcAddrOf_eq_dist hk] at he
  have hn := allAddrs_nodup
  unfold epaxos_dist.Deploy.allAddrs at hn
  have h1 : EpCfg.cfgD.master ∈ EpCfg.cfgD.addrs := EpCfg.cfgD.mem_addrs_master
  have h2 : EpCfg.cfgD.master ∈ EpCfg.cfgD.rpcAddrs := by
    rw [← show masterAddr = EpCfg.cfgD.master from rfl, ← he]
    exact List.mem_map_of_mem (peerAddrOf_mem hk)
  exact (List.nodup_append.1 hn).2.2 _ h1 _ h2 rfl

/-! ## The master's wildcard -/

theorem sint_masterPort : sint.Z masterPort = epaxos_dist.portNat masterAddr := by
  have := epaxos_dist.portNat_le masterAddr_ok
  unfold masterPort; word

theorem masterLis_eq : masterLis = go!":" ++ fmt.decimalNat (epaxos_dist.portNat masterAddr) := by
  unfold masterLis; rw [sint_masterPort, fmt.decimal_natCast]

theorem masterLis_ok : listenOk masterLis = true := by
  rw [masterLis_eq]; exact epaxos_dist.listenOk_any masterAddr_ok

theorem masterLis_wild : wildPort masterLis = some (fmt.decimalNat (epaxos_dist.portNat masterAddr)) := by
  rw [masterLis_eq]; exact epaxos_dist.wildPort_any _

/-- The master's wildcard takes the master's address. -/
theorem masterLis_master : lisAccepts masterLis masterAddr := by
  rw [epaxos_dist.lisAccepts_wild_iff masterLis_wild masterAddr_ok]
  exact epaxos_dist.portOf_addrOk masterAddr_ok

/-- The master's wildcard takes no other address of the deployment. -/
theorem masterLis_alone {a : GoString} (ha : a ∈ EpCfg.cfgD.allAddrs) (h : lisAccepts masterLis a) :
    a = masterAddr :=
  EpCfg.cfgWF.lisAccepts_wild ha masterLis_wild h

/-- The master's wildcard takes no replica net/rpc address. -/
theorem wild_not_replicaRpc (a : GoString) (ha : lisAccepts masterLis a) (hr : a ∈ replicaRpcAddrs) :
    False := by
  have := masterLis_alone (replicaRpcAddrs_all a hr) ha
  subst this
  exact masterAddr_not_replicaRpc hr

end cfg

namespace examples.epaxosnet

variable [EpCfg]

/-- The client machines' serve addresses (Go's `d.Clients`). -/
def epClientAddrs : List GoString := EpCfg.cfgD.clients

/-- The addresses the start takes (`ep_start`): the replicas' peer addresses and rpc addresses. -/
def epStartAddrs : List GoString := replicaAddrs ++ replicaRpcAddrs

/-- The deployment's exact addresses (the bridge's `addrs`): the start's and the client machines'.
The master's is not one: its wildcard listener `masterLis` takes it. -/
def epAddrs : List GoString := epStartAddrs ++ epClientAddrs

end examples.epaxosnet

end github_com.imdea_software.swiftpaxos_epaxos

end Perennial
