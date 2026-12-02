/- Lean-first (no Rocq counterpart).

# gryff's deployment, as the protocol proofs see it: the class `GryffCfg`

The proofs of the master, the replicas, the registration exchange, the listeners and the driver are
about one well-formed deployment (`GryffCfg.cfgD`, `GryffCfg.cfgWF`), the one the programs were given
(the top level makes the instance from `d`, `TopLevelRobustness.lean`). Under the names the kit's
fixed addresses had (until 2026-12-01 `127.0.0.1:7501..7504`, the net/rpc ports `8502..8504`, six
clients at `127.0.0.1:7511..7516`), so that the proofs read the same:

* replica node `k < nR` (replica `k` of the deployment, `nR` its number of replicas) at `portAddr k` (`addrOf k`), registering
  `(ipOf k, portNum k)` (Go's `strings.Split(a, ":")` and `atoi`), its peer-and-client wildcard
  listener `lisAddrOf (portAddr k)` (`Proto/Wire.lean`), its net/rpc address `replicaRpcAddr k` (Go's
  `RPCAddr`, as the master forms it: `Sprintf("%s:%d", ip, port + 1000)`) and listener
  `replicaRpcLis k` (`serverlib.Serve`'s `Sprintf(":%d", port + 1000)`);
* the master at `masterRpcAddr` (`d.Master`), its wildcard listener `masterRpcLis`
  (`masterlib.NewMaster`'s `Sprintf(":%d", port)`);
* the clients' serve addresses `clientAddrs` (`d.Clients`) and their number `nClients`;
* the facts the fixed addresses gave by computation, from `Deployment.WF`: validity, distinctness,
  the shape `ip ++ ":" ++ decimal port`, each wildcard taking its own address and no other.
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.AddrFacts
public import Gryff.Proof.gryff.Model.GrN

@[expose] public section

noncomputable section

namespace Perennial

namespace gryff

open Net gryff_dist

/-- **The deployment the proofs are about**: well formed (Go's `WellFormed` returned true), with
the model's replica count (`model.GrN`, the instance argument) its number of replicas. -/
class GryffCfg [model.GrN] where
  cfgD : gryff_dist.Deployment
  cfgWF : cfgD.WF
  cfg_nr : cfgD.replicas.length = model.nR

section cfg
variable [model.GrN] [GryffCfg]

/-- Replica node `k`'s peer-and-client address (`d.Replicas[k]`). -/
def portAddr (k : Nat) : GoString := GryffCfg.cfgD.replicas.getD k go!""

/-- The replicas' peer-and-client addresses. -/
def replicaAddrs : List GoString := (List.range model.nR).map portAddr

/-- Replica node `k`'s IP (`RegisterWithMaster`'s `myAddr`: the driver's `hp[0]`). -/
def ipOf (k : Nat) : GoString := hostOf (portAddr k)

/-- Replica node `k`'s port (`RegisterWithMaster`'s `portnum`: the driver's `atoi(hp[1])`). -/
def portNum (k : Nat) : w64 := W64 (portNat (portAddr k) : Int)

/-- Replica node `k`'s `"addr:port"`, as the master formats it (`portAddr k`). -/
def addrOf (k : Nat) : GoString := portAddr k

/-- The master's rpc address (what the replicas dial: `d.Master`). -/
def masterRpcAddr : GoString := GryffCfg.cfgD.master

/-- The master's rpc listener (`masterlib.NewMaster`'s `Listen(":port")`). -/
def masterRpcLis : GoString := go!":" ++ fmt.decimalNat (portNat masterRpcAddr)

/-- Replica node `k`'s rpc address (what the master dials: its address, port + 1000). -/
def replicaRpcAddr (k : Nat) : GoString := gryff_dist.rpcAddrOf (portAddr k)

/-- Replica node `k`'s rpc listener (`serverlib.Serve(port + 1000)`'s `Listen(":p")`). -/
def replicaRpcLis (k : Nat) : GoString := go!":" ++ fmt.decimalNat (portNat (portAddr k) + 1000)

/-- The replicas' rpc addresses. -/
def replicaRpcAddrs : List GoString := (List.range model.nR).map replicaRpcAddr

/-- The client machines' serve addresses (`d.Clients`). -/
def clientAddrs : List GoString := GryffCfg.cfgD.clients

/-- The number of clients. -/
def nClients : Nat := GryffCfg.cfgD.clients.length

/-! ## From `WF` -/

theorem cfg_nr : GryffCfg.cfgD.replicas.length = model.nR := GryffCfg.cfg_nr

theorem nClients_pos : 1 ≤ nClients := GryffCfg.cfgWF.nc_pos

theorem nClients_le : nClients ≤ 2 ^ 18 := GryffCfg.cfgWF.nc_le

theorem clientAddrs_length : clientAddrs.length = nClients := rfl

theorem portAddr_get {k : Nat} (hk : k < model.nR) : GryffCfg.cfgD.replicas[k]? = some (portAddr k) := by
  have hl := cfg_nr
  unfold portAddr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < GryffCfg.cfgD.replicas.length by omega)]
  rfl

theorem portAddr_mem {k : Nat} (hk : k < model.nR) : portAddr k ∈ GryffCfg.cfgD.replicas :=
  List.mem_of_getElem? (portAddr_get hk)

theorem replicaAddrs_eq_cfg : replicaAddrs = GryffCfg.cfgD.replicas := by
  apply List.ext_getElem?
  intro i
  have hl := cfg_nr
  rcases Nat.lt_or_ge i model.nR with hi | hi
  · rw [portAddr_get hi]
    unfold replicaAddrs
    simp [hi]
  · rw [List.getElem?_eq_none (by simp [replicaAddrs]; omega), List.getElem?_eq_none (by omega)]

theorem mem_replicaAddrs {a : GoString} : a ∈ replicaAddrs ↔ ∃ k, k < model.nR ∧ portAddr k = a := by
  unfold replicaAddrs; simp

theorem portAddr_all {k : Nat} (hk : k < model.nR) : portAddr k ∈ GryffCfg.cfgD.allAddrs :=
  GryffCfg.cfgD.addrs_sub _ (GryffCfg.cfgD.mem_addrs_replica (portAddr_mem hk))

theorem portAddr_ok {k : Nat} (hk : k < model.nR) : addrOk (portAddr k) = true :=
  GryffCfg.cfgWF.ok _ (portAddr_all hk)

theorem replicaAddrs_ok : ∀ a ∈ replicaAddrs, addrOk a = true := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := mem_replicaAddrs.1 ha
  exact portAddr_ok hk

theorem masterRpcAddr_all : masterRpcAddr ∈ GryffCfg.cfgD.allAddrs :=
  GryffCfg.cfgD.addrs_sub _ GryffCfg.cfgD.mem_addrs_master

theorem masterRpcAddr_ok : addrOk masterRpcAddr = true :=
  GryffCfg.cfgWF.ok _ masterRpcAddr_all

theorem replicaRpcAddr_all {k : Nat} (hk : k < model.nR) : replicaRpcAddr k ∈ GryffCfg.cfgD.allAddrs :=
  GryffCfg.cfgD.rpcAddrs_sub _ (List.mem_map_of_mem (portAddr_mem hk))

theorem replicaRpcAddr_ok (k : Nat) (hk : k < model.nR) : addrOk (replicaRpcAddr k) = true :=
  GryffCfg.cfgWF.ok _ (replicaRpcAddr_all hk)

theorem clientAddrs_all {a : GoString} (ha : a ∈ clientAddrs) : a ∈ GryffCfg.cfgD.allAddrs :=
  GryffCfg.cfgD.addrs_sub _ (GryffCfg.cfgD.mem_addrs_client ha)

theorem clientAddrs_ok {a : GoString} (ha : a ∈ clientAddrs) : addrOk a = true :=
  GryffCfg.cfgWF.ok _ (clientAddrs_all ha)

/-! ## Ports -/

theorem portNat_portAddr {k : Nat} (hk : k < model.nR) :
    1 ≤ portNat (portAddr k) ∧ portNat (portAddr k) + 1000 ≤ 65535 := by
  have h1 := portNat_le (portAddr_ok hk)
  have h2 := portNat_le (replicaRpcAddr_ok _ hk)
  have h3 := (rpcAddrOf_host_port (portAddr_ok hk) (replicaRpcAddr_ok _ hk)).2
  unfold replicaRpcAddr at h2
  rw [h3] at h2
  exact ⟨h1.1, h2.2⟩

theorem sint_portNum {k : Nat} (hk : k < model.nR) : sint.Z (portNum k) = portNat (portAddr k) := by
  have := portNat_portAddr hk
  unfold portNum; word

theorem sint_portNum_rpc {k : Nat} (hk : k < model.nR) :
    sint.Z (portNum k + W64 1000) = portNat (portAddr k) + 1000 := by
  have := portNat_portAddr hk
  unfold portNum; word

/-- Replica node `k`'s rpc address is its host and its port plus 1000. -/
theorem replicaRpcAddr_host_port {k : Nat} (hk : k < model.nR) :
    hostOf (replicaRpcAddr k) = ipOf k ∧ portNat (replicaRpcAddr k) = portNat (portAddr k) + 1000 :=
  rpcAddrOf_host_port (portAddr_ok hk) (replicaRpcAddr_ok _ hk)

/-- What the master formats (`fmt.Sprintf("%s:%d", Addr, Port)`) for node `k`'s registration is
its address. -/
theorem portAddr_fmt {k : Nat} (hk : k < model.nR) :
    ipOf k ++ go!":" ++ fmt.decimal (sint.Z (portNum k)) = portAddr k :=
  sprintf_hostPort_sint (portAddr_ok hk)

/-- What the master dials (`fmt.Sprintf("%s:%d", addr, port + 1000)`) for node `k` is its rpc
address. -/
theorem replicaRpcAddr_fmt {k : Nat} (hk : k < model.nR) :
    ipOf k ++ go!":" ++ fmt.decimal (portNat (portAddr k) + 1000 : Nat) = replicaRpcAddr k := by
  rw [fmt.decimal_natCast]
  rfl

/-- Replica node `k`'s IP is short (a valid address has at most 21 bytes). -/
theorem ipOf_length {k : Nat} (hk : k < model.nR) : (ipOf k).length ≤ 21 := by
  have h := Net.addrOk_length (portAddr_ok hk)
  have hs := (addrOk_shape (portAddr_ok hk)).1
  unfold ipOf
  have : (portAddr k).length = (hostOf (portAddr k)).length + 1 +
      (fmt.decimalNat (portNat (portAddr k))).length := by
    conv => lhs; rw [hs]
    simp; omega
  omega

/-- Replica node `k`'s IP is not empty. -/
theorem ipOf_ne_nil {k : Nat} (hk : k < model.nR) : ipOf k ≠ [] := hostOf_ne_nil (portAddr_ok hk)

/-- Replica node `k`'s port is not 0. -/
theorem portNum_ne_zero {k : Nat} (hk : k < model.nR) : portNum k ≠ W64 0 := by
  have := portNat_portAddr hk
  intro h
  have h2 := sint_portNum hk
  rw [h] at h2
  have : sint.Z (W64 0) = 0 := rfl
  omega

/-- Replica node `k`'s IP has no colon. -/
theorem ipOf_colon {k : Nat} (hk : k < model.nR) : (58 : w8) ∉ ipOf k :=
  (addrOk_shape (portAddr_ok hk)).2.1

/-- The master's port, as the driver passes it (`atoi(hp[1])`). -/
def masterPort : w64 := W64 (portNat masterRpcAddr : Int)

theorem masterPort_bounds : 1 ≤ portNat masterRpcAddr ∧ portNat masterRpcAddr ≤ 65535 :=
  portNat_le masterRpcAddr_ok

theorem sint_masterPort : sint.Z masterPort = portNat masterRpcAddr := by
  have := masterPort_bounds
  unfold masterPort; word

/-- The master's listener as `NewMaster` forms it (`Sprintf(":%d", port)`). -/
theorem masterRpcLis_fmt : go!":" ++ fmt.decimal (sint.Z masterPort) = masterRpcLis := by
  rw [sint_masterPort, fmt.decimal_natCast]; rfl

/-- Replica `k`'s rpc listener as `serverlib.Serve` forms it (`Sprintf(":%d", port + 1000)`). -/
theorem replicaRpcLis_fmt {k : Nat} (port : w64) (hport : sint.Z port = portNat (portAddr k) + 1000) :
    go!":" ++ fmt.decimal (sint.Z port) = replicaRpcLis k := by
  rw [hport, show ((portNat (portAddr k) : Int) + 1000) = ((portNat (portAddr k) + 1000 : Nat) : Int) by
    simp, fmt.decimal_natCast]; rfl

/-! ## Distinctness -/

theorem allAddrs_nodup : GryffCfg.cfgD.allAddrs.Nodup := GryffCfg.cfgWF.nodup

theorem replicas_nodup : GryffCfg.cfgD.replicas.Nodup := by
  have := allAddrs_nodup
  unfold gryff_dist.Deployment.allAddrs gryff_dist.Deployment.addrs at this
  exact ((List.nodup_cons.1 (List.nodup_append.1 this).1).2 |> List.nodup_append.1).1

theorem portAddr_inj {k1 k2 : Nat} (h1 : k1 < model.nR) (h2 : k2 < model.nR) (h : portAddr k1 = portAddr k2) :
    k1 = k2 := by
  have hn := replicas_nodup
  have g := portAddr_get h1
  have g' := portAddr_get h2
  rw [h] at g
  exact (hn.getElem?_inj (show k1 < GryffCfg.cfgD.replicas.length by rw [cfg_nr]; omega)).1
    (g.trans g'.symm)

theorem addrs_nodup : GryffCfg.cfgD.addrs.Nodup := (List.nodup_append.1 allAddrs_nodup).1

/-- An address of the deployment is no replica's net/rpc address. -/
theorem addr_ne_rpc {a b : GoString} (ha : a ∈ GryffCfg.cfgD.addrs) (hb : b ∈ GryffCfg.cfgD.rpcAddrs) :
    a ≠ b := by
  intro h
  subst h
  exact (List.nodup_append.1 allAddrs_nodup).2.2 _ ha _ hb rfl

theorem master_notin : GryffCfg.cfgD.master ∉ GryffCfg.cfgD.replicas ++ GryffCfg.cfgD.clients := by
  have hn := addrs_nodup
  unfold gryff_dist.Deployment.addrs at hn
  exact (List.nodup_cons.1 hn).1

theorem master_ne_portAddr {k : Nat} (hk : k < model.nR) : masterRpcAddr ≠ portAddr k := by
  intro h
  apply master_notin
  rw [show GryffCfg.cfgD.master = portAddr k from h]
  exact List.mem_append_left _ (portAddr_mem hk)

theorem client_ne_master {a : GoString} (ha : a ∈ clientAddrs) : a ≠ masterRpcAddr := by
  intro h
  apply master_notin
  rw [show GryffCfg.cfgD.master = a from h.symm]
  exact List.mem_append_right _ ha

theorem client_ne_portAddr {a : GoString} (ha : a ∈ clientAddrs) {k : Nat} (hk : k < model.nR) :
    a ≠ portAddr k := by
  intro h
  subst h
  have hn := addrs_nodup
  unfold gryff_dist.Deployment.addrs at hn
  exact (List.nodup_append.1 (List.nodup_cons.1 hn).2).2.2 _ (portAddr_mem hk) _ ha rfl

theorem portAddr_ne_rpc {i j : Nat} (hi : i < model.nR) (hj : j < model.nR) : portAddr i ≠ replicaRpcAddr j :=
  addr_ne_rpc (GryffCfg.cfgD.mem_addrs_replica (portAddr_mem hi)) (List.mem_map_of_mem (portAddr_mem hj))

theorem client_ne_rpc {a : GoString} (ha : a ∈ clientAddrs) {j : Nat} (hj : j < model.nR) :
    a ≠ replicaRpcAddr j :=
  addr_ne_rpc (GryffCfg.cfgD.mem_addrs_client ha) (List.mem_map_of_mem (portAddr_mem hj))

theorem replicaRpcAddr_inj {i j : Nat} (hi : i < model.nR) (hj : j < model.nR)
    (h : replicaRpcAddr i = replicaRpcAddr j) : i = j := by
  have hn : GryffCfg.cfgD.rpcAddrs.Nodup := (List.nodup_append.1 allAddrs_nodup).2.1
  have g : ∀ k, k < model.nR → GryffCfg.cfgD.rpcAddrs[k]? = some (replicaRpcAddr k) := by
    intro k hk
    unfold gryff_dist.Deployment.rpcAddrs
    rw [List.getElem?_map, portAddr_get hk]
    rfl
  have e := (g i hi).trans (h ▸ (g j hj).symm)
  exact (hn.getElem?_inj (show i < GryffCfg.cfgD.rpcAddrs.length by
    rw [gryff_dist.Deployment.length_rpcAddrs, gryff_dist.Deployment.nr, cfg_nr]; omega)).1 e

theorem clientAddrs_nodup : clientAddrs.Nodup := by
  have hn := addrs_nodup
  unfold gryff_dist.Deployment.addrs at hn
  exact (List.nodup_append.1 (List.nodup_cons.1 hn).2).2.1

/-! ## The wildcards -/

theorem masterRpcLis_wild : wildPort masterRpcLis = some (fmt.decimalNat (portNat masterRpcAddr)) :=
  wildPort_any _

theorem replicaRpcLis_wild {k : Nat} (hk : k < model.nR) :
    wildPort (replicaRpcLis k) = some (fmt.decimalNat (portNat (replicaRpcAddr k))) := by
  unfold replicaRpcLis
  rw [(replicaRpcAddr_host_port hk).2]
  exact wildPort_any _

theorem masterRpcLis_ok : listenOk masterRpcLis = true := listenOk_any masterRpcAddr_ok

theorem replicaRpcLis_eq {k : Nat} (hk : k < model.nR) :
    replicaRpcLis k = go!":" ++ fmt.decimalNat (portNat (replicaRpcAddr k)) := by
  unfold replicaRpcLis; rw [(replicaRpcAddr_host_port hk).2]

theorem replicaRpcLis_ok {k : Nat} (hk : k < model.nR) : listenOk (replicaRpcLis k) = true := by
  rw [replicaRpcLis_eq hk]; exact listenOk_any (replicaRpcAddr_ok _ hk)

/-- A wildcard at an address's port takes it. -/
theorem lisAccepts_own {la a : GoString} (ha : addrOk a = true)
    (hw : wildPort la = some (fmt.decimalNat (portNat a))) : lisAccepts la a := by
  rw [lisAccepts_wild_iff hw ha]
  exact portOf_addrOk ha

/-- The master's listener takes its address. -/
theorem masterRpcAddr_lis : lisAccepts masterRpcLis masterRpcAddr ∧ addrOk masterRpcAddr = true :=
  ⟨lisAccepts_own masterRpcAddr_ok masterRpcLis_wild, masterRpcAddr_ok⟩

/-- A wildcard address's listener takes no other address of the deployment. -/
theorem wild_alone {w a la : GoString} (hw : w ∈ GryffCfg.cfgD.wildAddrs)
    (ha : a ∈ GryffCfg.cfgD.allAddrs) (hla : wildPort la = some (fmt.decimalNat (portNat w)))
    (h : lisAccepts la a) : a = w :=
  GryffCfg.cfgWF.lisAccepts_wild hw ha hla h

theorem master_wild : masterRpcAddr ∈ GryffCfg.cfgD.wildAddrs := GryffCfg.cfgD.master_wild

theorem portAddr_wild {k : Nat} (hk : k < model.nR) : portAddr k ∈ GryffCfg.cfgD.wildAddrs :=
  GryffCfg.cfgD.replica_wild (portAddr_mem hk)

theorem replicaRpcAddr_wild {k : Nat} (hk : k < model.nR) : replicaRpcAddr k ∈ GryffCfg.cfgD.wildAddrs :=
  GryffCfg.cfgD.rpc_wild (portAddr_mem hk)

theorem replicaRpcAddr_ne_master {k : Nat} (hk : k < model.nR) : replicaRpcAddr k ≠ masterRpcAddr := by
  intro he
  have hn := allAddrs_nodup
  unfold gryff_dist.Deployment.allAddrs at hn
  have h1 : GryffCfg.cfgD.master ∈ GryffCfg.cfgD.addrs := GryffCfg.cfgD.mem_addrs_master
  have h2 : GryffCfg.cfgD.master ∈ GryffCfg.cfgD.rpcAddrs := by
    rw [← show masterRpcAddr = GryffCfg.cfgD.master from rfl, ← he]
    exact List.mem_map_of_mem (portAddr_mem hk)
  exact (List.nodup_append.1 hn).2.2 _ h1 _ h2 rfl

/-- Replica node `k`'s rpc listener takes its rpc address, and the master's listener does not. -/
theorem replicaRpcAddr_lis (k : Nat) (hk : k < model.nR) :
    lisAccepts (replicaRpcLis k) (replicaRpcAddr k) ∧ ¬ lisAccepts masterRpcLis (replicaRpcAddr k) :=
  ⟨lisAccepts_own (replicaRpcAddr_ok _ hk) (replicaRpcLis_wild hk),
   fun h => replicaRpcAddr_ne_master hk
     (wild_alone master_wild (replicaRpcAddr_all hk) masterRpcLis_wild h)⟩

/-- A listener `":p"` takes only addresses of port `p` (and itself). -/
theorem portOf_of_lisAccepts_any {p a : GoString} (h : lisAccepts (go!":" ++ p) a) :
    portOf a = some p := by
  rcases h with rfl | ⟨q, hq, hpq⟩
  · exact portOf_any p
  · rw [wildPort_any] at hq; cases hq; exact hpq

/-- Two listeners at two wildcard addresses' ports take no address in common, unless the addresses
are one. -/
theorem wild_disj {w1 w2 : GoString} (hw1 : w1 ∈ GryffCfg.cfgD.wildAddrs)
    (hw2 : w2 ∈ GryffCfg.cfgD.wildAddrs) (hne : w1 ≠ w2) :
    ∀ a, lisAccepts (go!":" ++ fmt.decimalNat (portNat w1)) a →
      ¬ lisAccepts (go!":" ++ fmt.decimalNat (portNat w2)) a := by
  intro a ha hb
  have hne' : portNat w1 ≠ portNat w2 :=
    fun e => hne (GryffCfg.cfgWF.port_alone hw2 (GryffCfg.cfgD.wildAddrs_sub _ hw1) e)
  have e1 := portOf_of_lisAccepts_any ha
  have e2 := portOf_of_lisAccepts_any hb
  rw [e1] at e2
  exact hne' (decimalNat_inj (Option.some.inj e2))

/-- The master's listener and replica `k`'s rpc listener take no address in common. -/
theorem master_not_replica_lis (k : Nat) (hk : k < model.nR) (a : GoString)
    (h1 : lisAccepts masterRpcLis a) : ¬ lisAccepts (replicaRpcLis k) a := by
  rw [replicaRpcLis_eq hk]
  exact wild_disj master_wild (replicaRpcAddr_wild hk) (replicaRpcAddr_ne_master hk).symm a h1

end cfg

end gryff

end Perennial
