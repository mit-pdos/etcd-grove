/- Lean-first (no Rocq counterpart).

# epaxos's deployment, as the proofs see it (the part `EpaxosStar/`'s own)

The deployment's record `epaxos_dist.Deploy` (Go's `epaxosnet.Deployment`, field by field) and what the
proofs say of it. `Epaxos/`'s version is about the top-level statement's `epaxos_dist.Deployment`
(`Spec/.../epaxosnet/TopLevelRobustness.lean`, which it imports); this one declares the record itself, so
that the class `EpCfg` (`EpCfg.lean`), and with it the client side, the replica framework and the master,
need no statement (notes/epaxos-optimized-quorum-plan.md §12.8, h130's restructuring). The statement,
written last (M3's B4), relates its `Deployment` to `Deploy` field by field. Otherwise as `Epaxos/`'s:

* the driver's address functions (`deployment.go`) on a string, as pure functions: `hostB` (Go's
  `host`: what precedes the last `:`, the string itself without one), `hostOf` (what precedes the
  first `:`: on a valid address, which has one colon, the same, `AddrFacts.hostB_addrOk`), `portNat`
  (Go's `port` on a valid address: its parse's port), `rpcAddrOf` (Go's `RPCAddr`: the host, the
  port plus `RPCOff` = 1000);
* its derived lists: every address `addrs` (Go's `Deployment.Addrs()`: the master's, the replicas',
  the clients'), the replicas' net/rpc addresses `rpcAddrs`, and `allAddrs` (Go's `all` in
  `WellFormed`: `addrs`, then `rpcAddrs`);
* **`Deploy.WF`**: Go's `WellFormed`, as a proposition; EPaxos*'s `MinReplicas` is 3 (`Epaxos/`'s 5).
-/
module

public import GooseLang.Ext.Net.Impl
public import Perennial.Proof.strings.Base
public import Perennial.Proof.fmt.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace epaxos_dist

/-- Go's `epaxosnet.Deployment`: the master's machine's address, the replicas' machines' addresses
(`replicas[i]` runs replica `i` of the deployment), the client machines' serve addresses. -/
structure Deploy where
  master : GoString
  replicas : List GoString
  clients : List GoString

/-! ## The driver's address functions -/

/-- `host`'s search over the first `n` bytes of `s`, from the last: `s` up to the last `:` among
them, or `s` itself if there is none. -/
def hostAux (s : GoString) : Nat → GoString
  | 0 => s
  | n + 1 => if s[n]? = some (W8 58) then s.take n else hostAux s n

/-- Go's `host(addr)`: `addr` up to its last `:` (`addr` itself if it has none). -/
def hostB (s : GoString) : GoString := hostAux s s.length

/-- What precedes the first `:` (`strings.Split(addr, ":")[0]`): on a valid address (one colon),
Go's `host` (`hostB_addrOk`). -/
def hostOf (a : GoString) : GoString := (strings.split a go!":").headD []

/-- Go's `port(addr)` on a valid address: its port (its parse's, `Net.parseAddr`); `0` for an invalid
one (on which the driver never relies). -/
def portNat (a : GoString) : Nat :=
  match Net.parseAddr a with
  | some (_, _, _, _, p) => p
  | none => 0

/-- Go's `RPCOff`: a replica's net/rpc port's offset above its port. -/
abbrev rpcOff : Nat := 1000

/-- Go's `RPCAddr(addr)` (`host(addr) + ":" + string(itoa(port(addr)+RPCOff))`): the host, `:`, the
port plus `RPCOff` in decimal. -/
def rpcAddrOf (a : GoString) : GoString := hostOf a ++ go!":" ++ fmt.decimalNat (portNat a + rpcOff)

/-- The decimal digits `itoa`'s loop prepends to its buffer while `n > 0`. -/
def itoaDigits (n : Nat) : List w8 :=
  if n = 0 then [] else itoaDigits (n / 10) ++ [W8 ((48 + n % 10 : Nat) : Int)]
termination_by n
decreasing_by omega

/-- Go's `itoa(n)`: `n` in decimal (`"0"` for `0`). -/
def itoaB (n : Nat) : List w8 := if n = 0 then [W8 48] else itoaDigits n

theorem itoaDigits_zero : itoaDigits 0 = [] := by
  rw [itoaDigits]; simp

theorem itoaDigits_pos (n : Nat) (h : n ≠ 0) :
    itoaDigits n = itoaDigits (n / 10) ++ [W8 ((48 + n % 10 : Nat) : Int)] := by
  rw [itoaDigits]; simp [h]

theorem itoaDigits_eq (n : Nat) (h : n ≠ 0) : itoaDigits n = fmt.decimalNat n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [itoaDigits_pos n h]
    by_cases h10 : n < 10
    · rw [fmt.decimalNat_of_lt h10, Nat.div_eq_of_lt h10, itoaDigits_zero, Nat.mod_eq_of_lt h10]
      rfl
    · rw [fmt.decimalNat_of_ge (by omega), ih (n / 10) (by omega) (by omega)]
      rfl

/-- `itoa` writes `n` as `%d` does. -/
theorem itoaB_eq (n : Nat) : itoaB n = fmt.decimalNat n := by
  unfold itoaB
  split
  · subst_vars; rw [fmt.decimalNat_of_lt (by decide)]; rfl
  · exact itoaDigits_eq n (by assumption)

/-! ## The deployment's lists -/

/-- The replicas' net/rpc addresses (Go's `RPCAddr(d.Replicas[i])`, replica `i`'s at `i`). -/
def Deploy.rpcAddrs (d : Deploy) : List GoString := d.replicas.map rpcAddrOf

/-- Every address of `d` (Go's `Deployment.Addrs()`): the master's, then the replicas', then the
clients'. -/
def Deploy.addrs (d : Deploy) : List GoString := d.master :: (d.replicas ++ d.clients)

/-- Every address `WellFormed` checks (Go's `all`): `addrs`, then the replicas' net/rpc addresses. -/
def Deploy.allAddrs (d : Deploy) : List GoString := d.addrs ++ d.rpcAddrs

/-- The number of replicas. -/
abbrev Deploy.nr (d : Deploy) : Nat := d.replicas.length

/-- The number of clients. -/
abbrev Deploy.nc (d : Deploy) : Nat := d.clients.length

/-- The fewest and the most replicas (Go's `MinReplicas`, `MaxReplicas`: the proof's, for now;
an odd number between them: N = 2F + 1, F = 1 to 3). -/
abbrev minReplicas : Nat := 3
abbrev maxReplicas : Nat := 7

/-- The most clients (Go's `MaxClients`: the code's, `int32` client ids). -/
abbrev maxClients : Nat := 2 ^ 31 - 1

/-- **A well-formed deployment** (Go's `epaxosnet.WellFormed`). -/
structure Deploy.WF (d : Deploy) : Prop where
  nr_odd : d.nr % 2 = 1
  nr_ge : minReplicas ≤ d.nr
  nr_le : d.nr ≤ maxReplicas
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.allAddrs.Nodup
  ok : ∀ a ∈ d.allAddrs, Net.addrOk a = true
  alone : ∀ a ∈ d.allAddrs, a ≠ d.master → portNat a ≠ portNat d.master

instance Deploy.WF.decidable (d : Deploy) : Decidable d.WF :=
  decidable_of_iff (d.nr % 2 = 1 ∧ minReplicas ≤ d.nr ∧ d.nr ≤ maxReplicas ∧ 1 ≤ d.nc ∧
      d.nc ≤ maxClients ∧ d.allAddrs.Nodup ∧ (∀ a ∈ d.allAddrs, Net.addrOk a = true) ∧
      (∀ a ∈ d.allAddrs, a ≠ d.master → portNat a ≠ portNat d.master))
    ⟨fun ⟨a0, a1, a, b, c, e, f, g⟩ => ⟨a0, a1, a, b, c, e, f, g⟩,
     fun ⟨a0, a1, a, b, c, e, f, g⟩ => ⟨a0, a1, a, b, c, e, f, g⟩⟩

/-! ## Membership -/

theorem Deploy.mem_addrs_master (d : Deploy) : d.master ∈ d.addrs := by
  simp [Deploy.addrs]

theorem Deploy.mem_addrs_replica (d : Deploy) {a : GoString} (h : a ∈ d.replicas) :
    a ∈ d.addrs := by
  simp [Deploy.addrs, h]

theorem Deploy.mem_addrs_client (d : Deploy) {a : GoString} (h : a ∈ d.clients) :
    a ∈ d.addrs := by
  simp [Deploy.addrs, h]

theorem Deploy.addrs_sub (d : Deploy) : ∀ a ∈ d.addrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_left _ h

theorem Deploy.rpcAddrs_sub (d : Deploy) : ∀ a ∈ d.rpcAddrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_right _ h

theorem Deploy.length_rpcAddrs (d : Deploy) : d.rpcAddrs.length = d.nr := by
  simp [Deploy.rpcAddrs]

end epaxos_dist

end Perennial
