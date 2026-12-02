/- Lean-first (no Rocq counterpart).

# swiftpaxos's addresses: the deployment's

The class `SwCfg` is the well-formed deployment the protocol proofs are about (`cfgD`, `cfgWF`), as
vr's `VsrWire.Cfg`; the address lists the proofs name are functions of it, under the names
`Addrs.lean` gave the fixed literal lists (that file goes when the proofs take `[SwCfg]`,
notes/swiftpaxos-plain-plan.md §8 "B1"): the master's SwiftPaxos address `masterAddr`, the replicas'
`replicaAddrs` and their net/rpc addresses `replicaRpcAddrs` (`RPCAddr`), the clients' serve,
configuration and start addresses, the servers' configuration addresses `confAddrs` (the master's,
then the replicas'), the net/rpc addresses `rpcAddrs` and listeners `rpcLis` (the master's wildcard
`":port"`, the replicas' exact net/rpc addresses), the replicas' peer listeners `replicaLis`
(`"0.0.0.0:port"`), and the addresses the start sets up (`plainAddrs`, `swStartAddrs`, `swAddrs`).
The old lists' orchestrator and client-node addresses are gone (the deployment has none). The
top-level proof makes the instance from a well-formed deployment; the instance gives the protocol
invariant's client count `SwCounts` (`toSwCounts`: `nc := len(d.Clients)`). From `WF.nodup` the
addresses' distinctness by kind (`count_sw`: `swAddrs_nodup`, `replicaAddrs_nodup`, the wildcard
owners are no exact address of the start), from `WF.alone` the owners' distinct ports.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.AddrFacts
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.swift.Counts

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.imdea_software.swiftpaxos

open swiftpaxos_dist

/-! ## Counting a deployment's addresses -/

theorem count_flatMap2 {β : Type} (f g : β → GoString) (x : GoString) : ∀ l : List β,
    (l.flatMap fun s => [f s, g s]).count x = (l.map f).count x + (l.map g).count x
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_cons, List.map_cons, List.count_append, count_flatMap2 f g x l]
    simp only [List.count_cons, List.count_nil]
    omega

theorem count_flatMap3 {β : Type} (f g h : β → GoString) (x : GoString) : ∀ l : List β,
    (l.flatMap fun s => [f s, g s, h s]).count x =
      (l.map f).count x + (l.map g).count x + (l.map h).count x
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_cons, List.map_cons, List.map_cons, List.count_append,
      count_flatMap3 f g h x l]
    simp only [List.count_cons, List.count_nil]
    omega

/-- Each address's count in `allAddrs`, by kind. -/
theorem _root_.Perennial.swiftpaxos_dist.Deployment.count_allAddrs (d : Deployment) (x : GoString) :
    d.allAddrs.count x = [d.master.addr].count x + [d.master.conf].count x +
      d.replicaAddrs.count x + (d.replicas.map ServerAddrs.conf).count x + d.serveAddrs.count x +
      (d.clients.map ClientAddrs.conf).count x + (d.clients.map ClientAddrs.start).count x +
      d.rpcAddrs.count x := by
  unfold Deployment.allAddrs Deployment.addrs Deployment.replicaAddrs Deployment.serveAddrs
  rw [List.count_append, List.count_append, List.count_append, count_flatMap2, count_flatMap3,
    show ([d.master.addr, d.master.conf] : List GoString) = [d.master.addr] ++ [d.master.conf] from rfl,
    List.count_append]
  omega

/-- The deployment the proof is about, well formed. -/
class SwCfg where
  cfgD : swiftpaxos_dist.Deployment
  cfgWF : cfgD.WF

section addrs
variable [SwCfg]

/-- The number of replicas. -/
abbrev nReplicas : Nat := SwCfg.cfgD.nr

/-- The number of clients. -/
abbrev nClients : Nat := SwCfg.cfgD.nc

/-- The master's SwiftPaxos address (its net/rpc server's, at its port on every local address). -/
abbrev masterAddr : GoString := SwCfg.cfgD.master.addr

/-- The replicas' SwiftPaxos addresses (replica `i`'s at `i`): SwiftPaxos's wire format. -/
abbrev replicaAddrs : List GoString := SwCfg.cfgD.replicaAddrs

/-- The replicas' net/rpc addresses (`RPCAddr`, replica `i`'s at `i`). -/
abbrev replicaRpcAddrs : List GoString := SwCfg.cfgD.rpcAddrs

/-- The client machines' serve addresses (remote's, client `c`'s at `c`). -/
abbrev clientAddrs : List GoString := SwCfg.cfgD.serveAddrs

/-- The client machines' configuration addresses. -/
abbrev clientConfAddrs : List GoString := SwCfg.cfgD.clients.map ClientAddrs.conf

/-- The client machines' start addresses. -/
abbrev clientStartAddrs : List GoString := SwCfg.cfgD.clients.map ClientAddrs.start

/-- The servers' configuration addresses: the master's, then the replicas'. -/
abbrev confAddrs : List GoString := SwCfg.cfgD.master.conf :: SwCfg.cfgD.replicas.map ServerAddrs.conf

/-- The master's port (the driver's `port(d.Master.Addr)`, which it passes to `master.New`). -/
abbrev masterPort : w64 := W64 (portNat masterAddr : Int)

/-- The master's net/rpc listener (the fork's `master.Run`: `fmt.Sprintf(":%d", port)`). -/
abbrev masterLis : GoString := go!":" ++ fmt.decimalNat (portNat masterAddr)

/-- A replica's peer listener for its address `a` (`waitForPeerConnections`: `"0.0.0.0:" + port`). -/
abbrev wildOfAddr (a : GoString) : GoString := go!"0.0.0.0:" ++ fmt.decimalNat (portNat a)

/-- The replicas' peer listeners (replica `i`'s at `i`). -/
abbrev replicaLis : List GoString := replicaAddrs.map wildOfAddr

/-- The net/rpc listeners: the master's wildcard and the replicas' net/rpc addresses (exact). -/
abbrev rpcLis : List GoString := masterLis :: replicaRpcAddrs

/-- The net/rpc addresses: the master's and the replicas'. -/
abbrev rpcAddrs : List GoString := masterAddr :: replicaRpcAddrs

/-- The addresses the start sets up with a plain protocol: the clients' configuration and start
addresses and the servers' configuration addresses. -/
abbrev plainAddrs : List GoString := clientConfAddrs ++ clientStartAddrs ++ confAddrs

/-- The addresses the start takes, unset: the plain addresses and the replicas' net/rpc addresses. -/
abbrev swStartAddrs : List GoString := plainAddrs ++ replicaRpcAddrs

/-- The deployment's exact addresses (the start's and the client machines' serve addresses): every
address of `allAddrs` but the wildcard owners' (`wildAddrs`). -/
abbrev swAddrs : List GoString := swStartAddrs ++ clientAddrs

/-! ## Their facts -/

theorem addrs_ok : ∀ a ∈ SwCfg.cfgD.allAddrs, Net.addrOk a = true := SwCfg.cfgWF.ok

theorem masterAddr_mem : masterAddr ∈ SwCfg.cfgD.allAddrs :=
  SwCfg.cfgD.addrs_sub _ SwCfg.cfgD.mem_addrs_master

theorem masterAddr_ok : Net.addrOk masterAddr = true := addrs_ok _ masterAddr_mem

theorem replicaAddrs_mem : ∀ a ∈ replicaAddrs, a ∈ SwCfg.cfgD.allAddrs :=
  fun a h => SwCfg.cfgD.addrs_sub _ (SwCfg.cfgD.replicaAddrs_sub a h)

theorem replicaAddrs_ok : ∀ a ∈ replicaAddrs, Net.addrOk a = true :=
  fun a h => addrs_ok a (replicaAddrs_mem a h)

theorem replicaRpcAddrs_ok : ∀ a ∈ replicaRpcAddrs, Net.addrOk a = true :=
  fun a h => addrs_ok a (SwCfg.cfgD.rpcAddrs_sub a h)

theorem clientAddrs_ok : ∀ a ∈ clientAddrs, Net.addrOk a = true :=
  fun a h => addrs_ok a (SwCfg.cfgD.addrs_sub _ (SwCfg.cfgD.serveAddrs_sub a h))

theorem clientConfAddrs_ok : ∀ a ∈ clientConfAddrs, Net.addrOk a = true := by
  intro a h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact addrs_ok _ (SwCfg.cfgD.addrs_sub _ (SwCfg.cfgD.mem_addrs_client hc).2.1)

theorem clientStartAddrs_ok : ∀ a ∈ clientStartAddrs, Net.addrOk a = true := by
  intro a h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact addrs_ok _ (SwCfg.cfgD.addrs_sub _ (SwCfg.cfgD.mem_addrs_client hc).2.2)

theorem confAddrs_ok : ∀ a ∈ confAddrs, Net.addrOk a = true := by
  intro a h
  rcases List.mem_cons.1 h with rfl | h
  · exact addrs_ok _ (SwCfg.cfgD.addrs_sub _ SwCfg.cfgD.mem_addrs_masterConf)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact addrs_ok _ (SwCfg.cfgD.addrs_sub _ (SwCfg.cfgD.mem_addrs_replica hs).2)

/-- Every exact address of the start is valid (`Start.lean`'s `swAddrs_ok`, for every deployment). -/
theorem swAddrs_ok : ∀ a ∈ swAddrs, Net.addrOk a = true := by
  intro a h
  simp only [swAddrs, swStartAddrs, plainAddrs, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact clientConfAddrs_ok a h
  · exact clientStartAddrs_ok a h
  · exact confAddrs_ok a h
  · exact replicaRpcAddrs_ok a h
  · exact clientAddrs_ok a h

theorem length_replicaAddrs : replicaAddrs.length = nReplicas := SwCfg.cfgD.length_replicaAddrs

theorem length_replicaRpcAddrs : replicaRpcAddrs.length = nReplicas := SwCfg.cfgD.length_rpcAddrs

theorem length_confAddrs : confAddrs.length = nReplicas + 1 := by
  simp [confAddrs, nReplicas]

theorem length_clientConfAddrs : clientConfAddrs.length = nClients := by
  simp [clientConfAddrs, nClients]

theorem length_clientStartAddrs : clientStartAddrs.length = nClients := by
  simp [clientStartAddrs, nClients]

theorem nReplicas_bounds : 1 ≤ nReplicas ∧ nReplicas ≤ 34 := ⟨SwCfg.cfgWF.nr_pos, SwCfg.cfgWF.nr_le⟩

theorem nClients_bounds : 1 ≤ nClients ∧ nClients ≤ 130 := ⟨SwCfg.cfgWF.nc_pos, SwCfg.cfgWF.nc_le⟩

/-- Every address of the deployment once (`WF.nodup`), by kind: the start's exact addresses
`swAddrs`, the replicas' and the master's (the wildcard owners). -/
theorem count_sw (x : GoString) :
    swAddrs.count x + replicaAddrs.count x + [masterAddr].count x ≤ 1 := by
  have h := List.nodup_iff_count.1 SwCfg.cfgWF.nodup x
  rw [Deployment.count_allAddrs] at h
  have e : swAddrs = SwCfg.cfgD.clients.map ClientAddrs.conf ++ SwCfg.cfgD.clients.map ClientAddrs.start ++
      ([SwCfg.cfgD.master.conf] ++ SwCfg.cfgD.replicas.map ServerAddrs.conf) ++ SwCfg.cfgD.rpcAddrs ++
      SwCfg.cfgD.serveAddrs := rfl
  rw [e]
  simp only [List.count_append]
  show _ + SwCfg.cfgD.replicaAddrs.count x + [SwCfg.cfgD.master.addr].count x ≤ 1
  omega

/-- The start's exact addresses are distinct (`WF.nodup`). -/
theorem swAddrs_nodup : swAddrs.Nodup :=
  List.nodup_iff_count.2 fun x => by have := count_sw x; omega

/-- The replicas' addresses are distinct (`WF.nodup`). -/
theorem replicaAddrs_nodup : replicaAddrs.Nodup :=
  List.nodup_iff_count.2 fun x => by have := count_sw x; omega

/-- A replica's index in `replicaAddrs` (the addresses are distinct). -/
theorem replicaAddrs_idxOf {k : Nat} {a : GoString} (h : replicaAddrs[k]? = some a) :
    replicaAddrs.idxOf? a = some k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.idxOf?_eq_some_iff.2 ⟨hk, rfl, fun j hj e => by
    have := (replicaAddrs_nodup.getElem_inj (hi := by omega) (hj := hk)).1 e
    omega⟩

theorem masterAddr_not_sw : masterAddr ∉ swAddrs := by
  intro hm
  have h1 := List.count_pos_iff.2 hm
  have h2 := count_sw masterAddr
  have h3 : [masterAddr].count masterAddr = 1 := List.count_singleton_self
  omega

theorem replica_not_sw {a : GoString} (ha : a ∈ replicaAddrs) : a ∉ swAddrs := by
  intro hm
  have h1 := List.count_pos_iff.2 hm
  have h2 := count_sw a
  have h3 := List.count_pos_iff.2 ha
  omega

theorem masterAddr_not_replica : masterAddr ∉ replicaAddrs := by
  intro hm
  have h1 := List.count_pos_iff.2 hm
  have h2 := count_sw masterAddr
  have h3 : [masterAddr].count masterAddr = 1 := List.count_singleton_self
  omega

/-- The start's exact addresses are the deployment's. -/
theorem swAddrs_sub {a : GoString} (ha : a ∈ swAddrs) : a ∈ SwCfg.cfgD.allAddrs := by
  have h1 := List.count_pos_iff.2 ha
  have e : swAddrs = SwCfg.cfgD.clients.map ClientAddrs.conf ++ SwCfg.cfgD.clients.map ClientAddrs.start ++
      ([SwCfg.cfgD.master.conf] ++ SwCfg.cfgD.replicas.map ServerAddrs.conf) ++ SwCfg.cfgD.rpcAddrs ++
      SwCfg.cfgD.serveAddrs := rfl
  rw [e] at h1
  simp only [List.count_append] at h1
  apply List.count_pos_iff.1
  rw [Deployment.count_allAddrs]
  omega

/-- The master's and each replica's ports are distinct (`WF.alone`). -/
theorem replica_port_ne_master {w : GoString} (hw : w ∈ replicaAddrs) : portNat w ≠ portNat masterAddr :=
  SwCfg.cfgWF.alone _ (List.mem_cons_self ..) w (replicaAddrs_mem w hw)
    (fun e => masterAddr_not_replica (show SwCfg.cfgD.master.addr ∈ replicaAddrs from e ▸ hw))

theorem replica_port_ne {w1 w2 : GoString} (h1 : w1 ∈ replicaAddrs) (h2 : w2 ∈ replicaAddrs)
    (hne : w1 ≠ w2) : portNat w2 ≠ portNat w1 :=
  SwCfg.cfgWF.alone _ (List.mem_cons_of_mem _ h1) w2 (replicaAddrs_mem w2 h2) (Ne.symm hne)

/-- **The deployment's client count** is the protocol invariant's (`SwCounts`, `Spec/.../swift/Counts.lean`):
`nc := len(d.Clients)`, `1 ≤ nc ≤ 130` from `WellFormed`. Every proof over `[SwCfg]` gets its `SwCounts`
from here. -/
instance toSwCounts : SwCounts := ⟨nClients, SwCfg.cfgWF.nc_pos, SwCfg.cfgWF.nc_le⟩

theorem swCounts_nc : SwCounts.nc = nClients := rfl

/-- Replica `k`'s address is its host, `:`, its port (`master/Addr.lean`'s `replicaAddrs_eq`, for
every deployment). -/
theorem replicaAddrs_shape {k : Nat} {a : GoString} (h : replicaAddrs[k]? = some a) :
    a = hostOf a ++ (58 : w8) :: fmt.decimalNat (portNat a) ∧ (58 : w8) ∉ hostOf a :=
  let hs := addrOk_shape (replicaAddrs_ok a (List.mem_of_getElem? h))
  ⟨hs.1, hs.2.1⟩

/-- Replica `k`'s net/rpc address is its address's host, `:`, its port plus 1000
(`replicaRpcAddrs_eq`). -/
theorem replicaRpcAddrs_get {k : Nat} {a : GoString} (h : replicaAddrs[k]? = some a) :
    replicaRpcAddrs[k]? = some (hostOf a ++ (58 : w8) :: fmt.decimalNat (portNat a + rpcOff)) := by
  rw [show replicaRpcAddrs = replicaAddrs.map rpcAddrOf from rfl, List.getElem?_map, h, Option.map_some, rpcAddrOf_eq]

/-- **`addrPort ip port` is replica `k`'s address only for its host and port** (`master/Addr.lean`'s
`addrPort_replica`). -/
theorem replicaAddrs_hostPort {k : Nat} {a ip : GoString} {n : Nat} (h : replicaAddrs[k]? = some a)
    (hip : (58 : w8) ∉ ip) (he : a = ip ++ (58 : w8) :: fmt.decimalNat n) :
    ip = hostOf a ∧ n = portNat a :=
  eq_hostPort (replicaAddrs_ok a (List.mem_of_getElem? h)) hip he

/-- **The master's address determines its port** (`client/ConnectSpecs.lean`'s `masterAddr_port`). -/
theorem masterAddr_hostPort {ip : GoString} {n : Nat} (hip : (58 : w8) ∉ ip)
    (he : masterAddr = ip ++ (58 : w8) :: fmt.decimalNat n) : ip = hostOf masterAddr ∧ n = portNat masterAddr :=
  eq_hostPort masterAddr_ok hip he

/-- A prefix `ip ++ ":"` of a replica's address is its host (`replica/ConnAddr.lean`'s `addr_split`). -/
theorem replica_addr_split {a ip : GoString} (ha : a ∈ replicaAddrs) (hip : ip ++ [(58 : w8)] <+: a) :
    ∃ port : GoString, strings.split a [(58 : w8)] = [ip, port] ∧ ip ++ [(58 : w8)] ++ port = a :=
  let h := prefix_colon (replicaAddrs_ok a ha) hip
  ⟨_, h.2.1, h.2.2⟩

/-- The replica's peer listener (`replica.wildOf a`, `"0.0.0.0:" + strings.Split(a, ":")[1]`) is
`wildOfAddr a`. -/
theorem wildOf_eq {a : GoString} (ha : Net.addrOk a = true) :
    go!"0.0.0.0:" ++ (strings.split a [(58 : w8)]).getD 1 [] = wildOfAddr a := by
  rw [getD_one_split ha]

/-- `fmt.Sprintf(":%d", port)` of the master's port is its listener. -/
theorem masterLis_sprintf : go!":" ++ fmt.decimal (sint.Z masterPort) = masterLis := by
  have hle := portNat_le masterAddr_ok
  have hz : sint.Z masterPort = (portNat masterAddr : Int) := by simp only [masterPort]; word
  rw [hz, fmt.decimal_natCast]

/-- **The master's wildcard listener takes no other address of the deployment.** -/
theorem masterLis_alone {a : GoString} (ha : a ∈ SwCfg.cfgD.allAddrs) (h : Net.lisAccepts masterLis a) :
    a = masterAddr :=
  SwCfg.cfgWF.lisAccepts_wild (List.mem_cons_self ..) ha (wildPort_any _) h

/-- **A replica's peer listener takes no other address of the deployment.** -/
theorem replicaLis_alone {w a : GoString} (hw : w ∈ replicaAddrs) (ha : a ∈ SwCfg.cfgD.allAddrs)
    (h : Net.lisAccepts (wildOfAddr w) a) : a = w :=
  SwCfg.cfgWF.lisAccepts_wild (List.mem_cons_of_mem _ hw) ha (wildPort_zero _) h

end addrs

end github_com.imdea_software.swiftpaxos

end Perennial
