/- Lean-first (no Rocq counterpart).

# quepaxa's addresses: the deployment's

The class `QpCfg` is the well-formed deployment the protocol proofs are about (`cfgD`, `cfgWF`), as
rabia's `RbCfg` and vr's `VsrWire.Cfg`. The address vocabulary the proofs name is lookups into it
(until 2026-12-02 the kit's fixed literal addresses, `127.0.0.1:76xx`): the number of servers `nS`
(QuePaxa's replicas `1..nS`, server `k - 1` running replica `k`) and of clients `nC`; replica `k`'s
proxy, recorder and configuration addresses (`proxyAddr k`, `recAddr k`, `confAddr k`, 1-based as
QuePaxa's names), client `c`'s QuePaxa and configuration addresses (`clientAddr c`, `cconfAddr c`,
0-based); the wildcards the proxies and recorders listen at (`proxyLis k`, `recLis k`: `"0.0.0.0:"`
and the port, as `proxy.go` and `recorder.go` form them from the configuration); and a configuration
the deployment's machines accept (`QConf.ok`: `N` the number of servers, `okFor`).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.AddrFacts
public import QuePaxa.Proof.raxos.Pure.Conf

@[expose] public section

noncomputable section

namespace Perennial

namespace raxos

open quepaxa_dist

/-- The decimal digits of `n` (`strconv.Itoa`). -/
def decStr (n : Nat) : GoString := (toString n).toUTF8.toList.map (fun b => BitVec.ofNat 8 b.toNat)

/-- The deployment the proof is about, well formed. -/
class QpCfg where
  cfgD : quepaxa_dist.Deployment
  cfgWF : cfgD.WF

section addrs
variable [QpCfg]

/-- The number of servers (every server runs a replica: the configuration's `N`). -/
abbrev nS : Nat := QpCfg.cfgD.ns

/-- The number of clients (client `c`'s QuePaxa name is `21 + c`). -/
abbrev nC : Nat := QpCfg.cfgD.nc

/-- Replica `k`'s proxy address (`1 ≤ k ≤ nS`; server `k - 1`'s). -/
def proxyAddr (k : Nat) : GoString := QpCfg.cfgD.proxyAddrs.getD (k - 1) []

/-- Replica `r`'s recorder address (`1 ≤ r ≤ nS`; server `r - 1`'s, on its proxy's host). -/
def recAddr (r : Nat) : GoString := QpCfg.cfgD.recAddrs.getD (r - 1) []

/-- Replica `k`'s server machine's configuration address (`1 ≤ k ≤ nS`). -/
def confAddr (k : Nat) : GoString := QpCfg.cfgD.confAddrs.getD (k - 1) []

/-- Client `c`'s QuePaxa address (`c < nC`): its listener for the proxies' connections back. -/
def clientAddr (c : Nat) : GoString := QpCfg.cfgD.clientAddrs.getD c []

/-- Client machine `c`'s configuration address (`c < nC`). -/
def cconfAddr (c : Nat) : GoString := QpCfg.cfgD.cconfAddrs.getD c []

/-- Client machine `c`'s serve address (`c < nC`; remote's). -/
def serveAddr (c : Nat) : GoString := QpCfg.cfgD.serveAddrs.getD c []

/-- Replica `r`'s recorder's listening address (`recorder.go`: `"0.0.0.0:" + RECORDERPORT`, the
wildcard with `recAddr r`'s port, D21). -/
def recLis (r : Nat) : GoString := go!"0.0.0.0:" ++ fmt.decimalNat (portNat (recAddr r))

/-- Proxy `k`'s listening address (`proxy.go`'s `serverAddress`, `"0.0.0.0:" + port`: the
wildcard with `proxyAddr k`'s port, D21). -/
def proxyLis (k : Nat) : GoString := go!"0.0.0.0:" ++ fmt.decimalNat (portNat (proxyAddr k))

/-- **A configuration the deployment's machines accept** (`decode(b, ns)`): `N` the number of
servers, the other bounds `valid`'s. -/
def _root_.Perennial.raxos.pure.QConf.ok (c : pure.QConf) : Prop := c.okFor nS

instance (c : pure.QConf) : Decidable c.ok := by
  unfold pure.QConf.ok pure.QConf.okFor pure.QConf.valid; infer_instance

theorem _root_.Perennial.raxos.pure.QConf.ok.valid {c : pure.QConf} (h : c.ok) : c.valid := h.2

theorem _root_.Perennial.raxos.pure.QConf.ok.n_eq {c : pure.QConf} (h : c.ok) : c.n = nS := h.1

theorem _root_.Perennial.raxos.pure.QConf.ok.n_le {c : pure.QConf} (h : c.ok) : c.n ≤ 255 :=
  h.2.2.1

theorem _root_.Perennial.raxos.pure.QConf.ok.n_pos {c : pure.QConf} (h : c.ok) : 1 ≤ c.n := h.2.1

theorem encConf_inj {c1 c2 : pure.QConf} (h1 : c1.ok) (h2 : c2.ok)
    (h : pure.encConf c1 = pure.encConf c2) : c1 = c2 :=
  pure.encConf_inj_valid h1.valid h2.valid h

/-! ## Their facts -/

theorem nS_pos : 1 ≤ nS := QpCfg.cfgWF.ns_pos
theorem nS_le : nS ≤ 255 := QpCfg.cfgWF.ns_le
theorem nC_pos : 1 ≤ nC := QpCfg.cfgWF.nc_pos

/-- The workload's tickets (one per replica, client and request) are fewer than `MaxSlots`. -/
theorem slots_lt : nS * nC * 20 < 1000000 := QpCfg.cfgWF.slots

theorem nC_lt : nC < 50000 := by
  have := slots_lt; have := nS_pos
  have : nC * 20 ≤ nS * nC * 20 := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem getD_mem {l : List GoString} {k : Nat} (hk : k < l.length) : l.getD k [] ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk

theorem getD_eq_getElem {l : List GoString} {k : Nat} (hk : k < l.length) :
    l.getD k [] = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-- Server `k - 1`'s addresses. -/
theorem server_get {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) :
    ∃ s, QpCfg.cfgD.servers[k - 1]? = some s ∧ proxyAddr k = s.proxy ∧ recAddr k = s.recorder ∧
      confAddr k = s.conf := by
  have hl : k - 1 < QpCfg.cfgD.servers.length := by simp only [nS, Deployment.ns] at hk; omega
  refine ⟨_, List.getElem?_eq_getElem hl, ?_, ?_, ?_⟩ <;>
    simp [proxyAddr, recAddr, confAddr, Deployment.proxyAddrs, Deployment.recAddrs,
      Deployment.confAddrs, List.getD_eq_getElem?_getD, hl]

/-- Client `c`'s addresses. -/
theorem client_get {c : Nat} (hc : c < nC) :
    ∃ a, QpCfg.cfgD.clients[c]? = some a ∧ clientAddr c = a.client ∧ cconfAddr c = a.conf ∧
      serveAddr c = a.serve := by
  have hl : c < QpCfg.cfgD.clients.length := hc
  refine ⟨_, List.getElem?_eq_getElem hl, ?_, ?_, ?_⟩ <;>
    simp [clientAddr, cconfAddr, serveAddr, Deployment.clientAddrs, Deployment.cconfAddrs,
      Deployment.serveAddrs, List.getD_eq_getElem?_getD, hl]

theorem proxyAddr_mem {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : proxyAddr k ∈ QpCfg.cfgD.addrs := by
  obtain ⟨s, hs, h, -, -⟩ := server_get hk
  rw [h]; exact (QpCfg.cfgD.mem_addrs_server (List.mem_of_getElem? hs)).1
theorem recAddr_mem {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : recAddr k ∈ QpCfg.cfgD.addrs := by
  obtain ⟨s, hs, -, h, -⟩ := server_get hk
  rw [h]; exact (QpCfg.cfgD.mem_addrs_server (List.mem_of_getElem? hs)).2.1
theorem confAddr_mem {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : confAddr k ∈ QpCfg.cfgD.addrs := by
  obtain ⟨s, hs, -, -, h⟩ := server_get hk
  rw [h]; exact (QpCfg.cfgD.mem_addrs_server (List.mem_of_getElem? hs)).2.2
theorem clientAddr_mem {c : Nat} (hc : c < nC) : clientAddr c ∈ QpCfg.cfgD.addrs := by
  obtain ⟨a, ha, h, -, -⟩ := client_get hc
  rw [h]; exact (QpCfg.cfgD.mem_addrs_client (List.mem_of_getElem? ha)).1
theorem cconfAddr_mem {c : Nat} (hc : c < nC) : cconfAddr c ∈ QpCfg.cfgD.addrs := by
  obtain ⟨a, ha, -, h, -⟩ := client_get hc
  rw [h]; exact (QpCfg.cfgD.mem_addrs_client (List.mem_of_getElem? ha)).2.1
theorem serveAddr_mem {c : Nat} (hc : c < nC) : serveAddr c ∈ QpCfg.cfgD.addrs := by
  obtain ⟨a, ha, -, -, h⟩ := client_get hc
  rw [h]; exact (QpCfg.cfgD.mem_addrs_client (List.mem_of_getElem? ha)).2.2

theorem proxyAddr_ok {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : Net.addrOk (proxyAddr k) = true :=
  QpCfg.cfgWF.ok _ (proxyAddr_mem hk)
theorem recAddr_ok' {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : Net.addrOk (recAddr k) = true :=
  QpCfg.cfgWF.ok _ (recAddr_mem hk)
theorem confAddr_ok {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : Net.addrOk (confAddr k) = true :=
  QpCfg.cfgWF.ok _ (confAddr_mem hk)
theorem clientAddr_ok {c : Nat} (hc : c < nC) : Net.addrOk (clientAddr c) = true :=
  QpCfg.cfgWF.ok _ (clientAddr_mem hc)
theorem cconfAddr_ok {c : Nat} (hc : c < nC) : Net.addrOk (cconfAddr c) = true :=
  QpCfg.cfgWF.ok _ (cconfAddr_mem hc)
theorem serveAddr_ok {c : Nat} (hc : c < nC) : Net.addrOk (serveAddr c) = true :=
  QpCfg.cfgWF.ok _ (serveAddr_mem hc)

/-- Replica `k`'s place in `List.range' 1 nS`. -/
theorem range'_get {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) : (List.range' 1 nS)[k - 1]? = some k := by
  rw [List.getElem?_range' (by omega)]; congr 1; omega

/-- Recorder `r`'s dialed address is valid and its wildcard takes it. -/
theorem recAddr_ok (r : Nat) (hr : 1 ≤ r ∧ r ≤ nS) :
    Net.addrOk (recAddr r) = true ∧ Net.lisAccepts (recLis r) (recAddr r) :=
  ⟨recAddr_ok' hr, (lisAccepts_wild_iff (wildPort_zero _) (recAddr_ok' hr)).2
    (portOf_addrOk (recAddr_ok' hr))⟩

/-- Proxy `k`'s wildcard takes its address. -/
theorem proxyLis_accepts (k : Nat) (hk : 1 ≤ k ∧ k ≤ nS) :
    Net.lisAccepts (proxyLis k) (proxyAddr k) :=
  (lisAccepts_wild_iff (wildPort_zero _) (proxyAddr_ok hk)).2 (portOf_addrOk (proxyAddr_ok hk))

/-- Recorder `r`'s wildcard is a valid listening address. -/
theorem recLis_listenOk (r : Nat) (hr : 1 ≤ r ∧ r ≤ nS) : Net.listenOk (recLis r) = true :=
  listenOk_zero (recAddr_ok' hr)

/-- Proxy `k`'s wildcard is a valid listening address. -/
theorem proxyLis_listenOk (k : Nat) (hk : 1 ≤ k ∧ k ≤ nS) : Net.listenOk (proxyLis k) = true :=
  listenOk_zero (proxyAddr_ok hk)

end addrs

end raxos

end Perennial
