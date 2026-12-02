/- Lean-first (no Rocq counterpart).

# gryff's deployment, as the proofs see it

The statement's deployment `gryff_dist.Deployment`
(`Gryff/Spec/.../gryffnet/TopLevelRobustness.lean`) and what the proofs say of it:

* the driver's address functions (`deployment.go`) on a string, as pure functions: `hostB` (Go's
  `host`: what precedes the last `:`, the string itself without one), `hostOf` (what precedes the
  first `:`: on a valid address, which has one colon, the same, `AddrFacts.hostB_addrOk`), `portNat`
  (Go's `port` on a valid address: its parse's port), `rpcAddrOf` (Go's `RPCAddr`: the host, the
  port plus `RPCOff` = 1000);
* its derived lists: every address `addrs` (Go's `Deployment.Addrs()`: the master's, the replicas',
  the clients'), the replicas' net/rpc addresses `rpcAddrs`, `allAddrs` (Go's `all` in
  `WellFormed`: `addrs`, then `rpcAddrs`), and `wildAddrs` (Go's `wild`: the addresses whose port a
  server listens at on every local address: the master's, then each replica's and its net/rpc
  address);
* **`Deployment.WF`**: Go's `WellFormed`, as a proposition (`WellFormed.lean` proves the Go function
  returns `decide d.WF`).
-/
module

public import Gryff.Spec.gryff.examples.gryffnet.TopLevelRobustness
public import GooseLang.Ext.Net.Impl
public import Perennial.Proof.strings.Base
public import Perennial.Proof.fmt.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace gryff_dist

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
def Deployment.rpcAddrs (d : Deployment) : List GoString := d.replicas.map rpcAddrOf

/-- Every address of `d` (Go's `Deployment.Addrs()`): the master's, then the replicas', then the
clients'. -/
def Deployment.addrs (d : Deployment) : List GoString := d.master :: (d.replicas ++ d.clients)

/-- Every address `WellFormed` checks (Go's `all`): `addrs`, then the replicas' net/rpc addresses. -/
def Deployment.allAddrs (d : Deployment) : List GoString := d.addrs ++ d.rpcAddrs

/-- The number of replicas. -/
abbrev Deployment.nr (d : Deployment) : Nat := d.replicas.length

/-- The number of clients. -/
abbrev Deployment.nc (d : Deployment) : Nat := d.clients.length

/-- The addresses whose port a server listens at on every local address (Go's `wild`): the
master's, then each replica's and its net/rpc address. -/
def Deployment.wildAddrs (d : Deployment) : List GoString :=
  d.master :: d.replicas.flatMap (fun a => [a, rpcAddrOf a])

/-- The most replicas (Go's `NReplicas`: the proof's; the fewest is 2). -/
abbrev nReplicas : Nat := 3

/-- The most clients (Go's `MaxClients`: the proof's request budget, `4 * 2 ^ 18` requests). -/
abbrev maxClients : Nat := 2 ^ 18

/-- **A well-formed deployment** (Go's `gryffnet.WellFormed`). -/
structure Deployment.WF (d : Deployment) : Prop where
  nr_two : 2 ≤ d.nr
  nr_le : d.nr ≤ nReplicas
  nc_pos : 1 ≤ d.nc
  nc_le : d.nc ≤ maxClients
  nodup : d.allAddrs.Nodup
  ok : ∀ a ∈ d.allAddrs, Net.addrOk a = true
  alone : ∀ w ∈ d.wildAddrs, ∀ a ∈ d.allAddrs, a ≠ w → portNat a ≠ portNat w

instance Deployment.WF.decidable (d : Deployment) : Decidable d.WF :=
  decidable_of_iff (2 ≤ d.nr ∧ d.nr ≤ nReplicas ∧ 1 ≤ d.nc ∧ d.nc ≤ maxClients ∧
      d.allAddrs.Nodup ∧ (∀ a ∈ d.allAddrs, Net.addrOk a = true) ∧
      (∀ w ∈ d.wildAddrs, ∀ a ∈ d.allAddrs, a ≠ w → portNat a ≠ portNat w))
    ⟨fun ⟨a0, a, b, c, e, f, g⟩ => ⟨a0, a, b, c, e, f, g⟩,
     fun ⟨a0, a, b, c, e, f, g⟩ => ⟨a0, a, b, c, e, f, g⟩⟩

/-! ## Membership -/

theorem Deployment.mem_addrs_master (d : Deployment) : d.master ∈ d.addrs := by
  simp [Deployment.addrs]

theorem Deployment.mem_addrs_replica (d : Deployment) {a : GoString} (h : a ∈ d.replicas) :
    a ∈ d.addrs := by
  simp [Deployment.addrs, h]

theorem Deployment.mem_addrs_client (d : Deployment) {a : GoString} (h : a ∈ d.clients) :
    a ∈ d.addrs := by
  simp [Deployment.addrs, h]

theorem Deployment.addrs_sub (d : Deployment) : ∀ a ∈ d.addrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_left _ h

theorem Deployment.rpcAddrs_sub (d : Deployment) : ∀ a ∈ d.rpcAddrs, a ∈ d.allAddrs :=
  fun _ h => List.mem_append_right _ h

theorem Deployment.length_rpcAddrs (d : Deployment) : d.rpcAddrs.length = d.nr := by
  simp [Deployment.rpcAddrs]

end gryff_dist

end Perennial
