/- Lean-first (no Rocq counterpart).

# rabia's addresses: the deployment's

The class `RbCfg` is the well-formed deployment the protocol proofs are about (`cfgD`, `cfgWF`), as
vr's `VsrWire.Cfg` and swiftpaxos's `SwCfg`. The address vocabulary the proofs name is lookups into
it (until 2026-12-01 the kit's fixed literal addresses, `Addrs.lean`): the number of servers `maxS`
and of clients `nC`, server `k`'s proxy, network and configuration addresses (`proxyAddr k`,
`netAddr k`, `cfgAddr k`), client `c`'s serve and configuration addresses (`cliAddr c`,
`cliCfgAddr c`), the addresses whose protocols the start sets (`protoAddrs`: every address but the
clients' serve addresses, which are remote's) and the addresses the start takes (`startAddrs`).
From `WF.nodup` each address has one role (`count_le`: its counts in the five lists sum to at most
one), hence the lists' distinctness and disjointness; from `WF`'s bounds, `maxS ≤ 255` and
`nC ≤ 2 ^ 27` (Go's `MaxClients`: each proxy's `uint32` batch numbers, up to 24 requests per client in the proof). The top-level proof makes the instance from a
well-formed deployment, and gives the configuration's number of servers (`model.RabiaNs`,
`RCfg.Ok`'s `n`: `toRabiaNs`, `ns := maxS`).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployDefs
public import Rabia.Proof.rabia.Core.Model

@[expose] public section

noncomputable section

namespace Perennial

namespace rabia

open rabia_dist

/-- The deployment the proof is about, well formed. -/
class RbCfg where
  cfgD : rabia_dist.Deployment
  cfgWF : cfgD.WF

section addrs
variable [RbCfg]

/-- The number of servers (every server runs Rabia: the configuration's `n`). -/
abbrev maxS : Nat := RbCfg.cfgD.ns

/-- The number of clients (client `c`'s Rabia client id is `c`). -/
abbrev nC : Nat := RbCfg.cfgD.nc

/-- Server `k`'s proxy address (`k < maxS`). -/
def proxyAddr (k : Nat) : GoString := RbCfg.cfgD.proxyAddrs.getD k []

/-- Server `k`'s network address (`k < maxS`; `Conf.Peers[k]`). -/
def netAddr (k : Nat) : GoString := RbCfg.cfgD.netAddrs.getD k []

/-- Server `k`'s configuration address (`k < maxS`). -/
def cfgAddr (k : Nat) : GoString := RbCfg.cfgD.cfgAddrs.getD k []

/-- Client `c`'s serve address (`c < nC`; remote's `ServeClient`, its protocols remote's). -/
def cliAddr (c : Nat) : GoString := RbCfg.cfgD.serveAddrs.getD c []

/-- Client `c`'s configuration address (`c < nC`). -/
def cliCfgAddr (c : Nat) : GoString := RbCfg.cfgD.cliCfgAddrs.getD c []

/-- The addresses whose protocols the start sets: the servers' proxy, network and configuration
addresses and the clients' configuration addresses (the clients' serve addresses are remote's). -/
abbrev protoAddrs : List GoString :=
  RbCfg.cfgD.proxyAddrs ++ RbCfg.cfgD.netAddrs ++ RbCfg.cfgD.cfgAddrs ++ RbCfg.cfgD.cliCfgAddrs

/-- The addresses the start takes, unset: `protoAddrs`, then the clients' serve addresses. -/
abbrev startAddrs : List GoString := protoAddrs ++ RbCfg.cfgD.serveAddrs

/-! ## Their facts -/

theorem maxS_pos : 1 ≤ maxS := RbCfg.cfgWF.ns_pos
theorem maxS_le : maxS ≤ 255 := RbCfg.cfgWF.ns_le
theorem nC_pos : 1 ≤ nC := RbCfg.cfgWF.nc_pos
theorem nC_le27 : nC ≤ 2 ^ 27 := RbCfg.cfgWF.nc_le
theorem nC_le : nC ≤ 2 ^ 32 := by have := nC_le27; omega

/-- The proxy's wait group (two routines per client) fits Go's `int32` counter. -/
theorem nC_lt_wg : nC < 2 ^ 30 := by have := nC_le27; omega

/-- The protocol's number of servers (`RCfg.Ok`'s `n`) is the deployment's. -/
instance RbCfg.toRabiaNs : model.RabiaNs := ⟨maxS, maxS_pos, maxS_le⟩

/-- A configuration's servers are the deployment's. -/
theorem _root_.Perennial.rabia.model.RCfg.Ok.n_le_maxS {c : model.RCfg} (h : c.Ok) : c.n ≤ maxS :=
  Nat.le_of_eq h.n_eq

theorem lt_w32_of_lt_nC {c : Nat} (h : c < nC) : c < 2 ^ 32 := Nat.lt_of_lt_of_le h nC_le
theorem lt_w32_of_lt_maxS {k : Nat} (h : k < maxS) : k < 2 ^ 32 := by
  have := maxS_le; omega

/-- Each address's count in `addrs`, by role. -/
theorem _root_.Perennial.rabia_dist.Deployment.count_addrs (d : Deployment) (x : GoString) :
    d.addrs.count x = d.proxyAddrs.count x + d.netAddrs.count x + d.cfgAddrs.count x +
      d.serveAddrs.count x + d.cliCfgAddrs.count x := by
  unfold Deployment.addrs
  simp only [List.count_append]

/-- **Each address has at most one role**, and is at most once in its list. -/
theorem count_le (x : GoString) :
    RbCfg.cfgD.proxyAddrs.count x + RbCfg.cfgD.netAddrs.count x + RbCfg.cfgD.cfgAddrs.count x +
      RbCfg.cfgD.serveAddrs.count x + RbCfg.cfgD.cliCfgAddrs.count x ≤ 1 := by
  rw [← Deployment.count_addrs]
  exact List.nodup_iff_count.1 RbCfg.cfgWF.nodup x

theorem nodup_of_count {l : List GoString} (h : ∀ x, l.count x ≤ 1) : l.Nodup :=
  List.nodup_iff_count.2 h

theorem proxyAddrs_nodup : RbCfg.cfgD.proxyAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; omega
theorem netAddrs_nodup : RbCfg.cfgD.netAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; omega
theorem cfgAddrs_nodup : RbCfg.cfgD.cfgAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; omega
theorem serveAddrs_nodup : RbCfg.cfgD.serveAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; omega
theorem cliCfgAddrs_nodup : RbCfg.cfgD.cliCfgAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; omega

theorem count_protoAddrs (x : GoString) :
    protoAddrs.count x = RbCfg.cfgD.proxyAddrs.count x + RbCfg.cfgD.netAddrs.count x +
      RbCfg.cfgD.cfgAddrs.count x + RbCfg.cfgD.cliCfgAddrs.count x := by
  simp only [protoAddrs, List.count_append]

theorem protoAddrs_nodup : protoAddrs.Nodup :=
  nodup_of_count fun x => by have := count_le x; rw [count_protoAddrs]; omega

theorem startAddrs_nodup : startAddrs.Nodup :=
  nodup_of_count fun x => by
    have := count_le x; simp only [startAddrs, List.count_append, count_protoAddrs]; omega

theorem mem_addrs_of_startAddrs {a : GoString} (h : a ∈ startAddrs) : a ∈ RbCfg.cfgD.addrs := by
  rw [← List.count_pos_iff] at h ⊢
  simp only [startAddrs, List.count_append, count_protoAddrs] at h
  rw [Deployment.count_addrs]; omega

/-- The start's addresses are the deployment's, in another order. -/
theorem startAddrs_perm : startAddrs.Perm RbCfg.cfgD.addrs := by
  rw [List.perm_iff_count]
  intro x
  simp only [startAddrs, List.count_append, count_protoAddrs, Deployment.count_addrs]
  omega

theorem startAddrs_ok : ∀ a ∈ startAddrs, Net.addrOk a = true :=
  fun a h => RbCfg.cfgWF.ok a (mem_addrs_of_startAddrs h)

/-- Two of the lists share no address. -/
theorem not_mem_of_count {l1 l2 : List GoString} {a : GoString} (h : l1.count a + l2.count a ≤ 1)
    (h1 : a ∈ l1) : a ∉ l2 := by
  intro h2
  rw [← List.count_pos_iff] at h1 h2
  omega

/-! ### The lookups -/

theorem getD_mem {l : List GoString} {k : Nat} (hk : k < l.length) : l.getD k [] ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk

theorem getElem?_getD {l : List GoString} {k : Nat} (hk : k < l.length) :
    l[k]? = some (l.getD k []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-- In a list without duplicates, the index of its `k`-th element is `k`. -/
theorem idxOf_getD {l : List GoString} (hl : l.Nodup) {k : Nat} (hk : k < l.length) :
    l.idxOf (l.getD k []) = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.Nodup.idxOf_getElem hl k hk

theorem proxyAddr_mem {k : Nat} (hk : k < maxS) : proxyAddr k ∈ RbCfg.cfgD.proxyAddrs :=
  getD_mem (by rw [Deployment.length_proxyAddrs]; exact hk)
theorem netAddr_mem {k : Nat} (hk : k < maxS) : netAddr k ∈ RbCfg.cfgD.netAddrs :=
  getD_mem (by rw [Deployment.length_netAddrs]; exact hk)
theorem cfgAddr_mem {k : Nat} (hk : k < maxS) : cfgAddr k ∈ RbCfg.cfgD.cfgAddrs :=
  getD_mem (by rw [Deployment.length_cfgAddrs]; exact hk)
theorem cliAddr_mem {c : Nat} (hc : c < nC) : cliAddr c ∈ RbCfg.cfgD.serveAddrs :=
  getD_mem (by rw [Deployment.length_serveAddrs]; exact hc)
theorem cliCfgAddr_mem {c : Nat} (hc : c < nC) : cliCfgAddr c ∈ RbCfg.cfgD.cliCfgAddrs :=
  getD_mem (by rw [Deployment.length_cliCfgAddrs]; exact hc)

theorem proxyAddr_idx {k : Nat} (hk : k < maxS) : RbCfg.cfgD.proxyAddrs.idxOf (proxyAddr k) = k :=
  idxOf_getD proxyAddrs_nodup (by rw [Deployment.length_proxyAddrs]; exact hk)
theorem netAddr_idx {k : Nat} (hk : k < maxS) : RbCfg.cfgD.netAddrs.idxOf (netAddr k) = k :=
  idxOf_getD netAddrs_nodup (by rw [Deployment.length_netAddrs]; exact hk)

theorem proxyAddr_inj {i j : Nat} (hi : i < maxS) (hj : j < maxS) (h : proxyAddr i = proxyAddr j) :
    i = j := by
  rw [← proxyAddr_idx hi, ← proxyAddr_idx hj, h]
theorem netAddr_inj {i j : Nat} (hi : i < maxS) (hj : j < maxS) (h : netAddr i = netAddr j) :
    i = j := by
  rw [← netAddr_idx hi, ← netAddr_idx hj, h]

theorem proxyAddrs_eq : RbCfg.cfgD.proxyAddrs = (List.range maxS).map proxyAddr := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < maxS
  · rw [getElem?_getD (by rw [Deployment.length_proxyAddrs]; exact hi), List.getElem?_map,
      List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [Deployment.length_proxyAddrs]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
theorem netAddrs_eq : RbCfg.cfgD.netAddrs = (List.range maxS).map netAddr := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < maxS
  · rw [getElem?_getD (by rw [Deployment.length_netAddrs]; exact hi), List.getElem?_map,
      List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [Deployment.length_netAddrs]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
theorem cfgAddrs_eq : RbCfg.cfgD.cfgAddrs = (List.range maxS).map cfgAddr := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < maxS
  · rw [getElem?_getD (by rw [Deployment.length_cfgAddrs]; exact hi), List.getElem?_map,
      List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [Deployment.length_cfgAddrs]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
theorem serveAddrs_eq : RbCfg.cfgD.serveAddrs = (List.range nC).map cliAddr := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < nC
  · rw [getElem?_getD (by rw [Deployment.length_serveAddrs]; exact hi), List.getElem?_map,
      List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [Deployment.length_serveAddrs]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
theorem cliCfgAddrs_eq : RbCfg.cfgD.cliCfgAddrs = (List.range nC).map cliCfgAddr := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < nC
  · rw [getElem?_getD (by rw [Deployment.length_cliCfgAddrs]; exact hi), List.getElem?_map,
      List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by rw [Deployment.length_cliCfgAddrs]; exact Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]

end addrs

end rabia

end Perennial
