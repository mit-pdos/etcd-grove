/- Lean-first (no Rocq counterpart).

# hraft's machines, by index

The programs of the statements' machines, named (`orchProg`, `clientProg`, `serverProg`,
`rserverProg`: the statement file writes them inline in `hraft_dist.machines`, `crashServers`,
`stableMachines`; `machines_eq`, `crashServers_eq`, `stableMachines_eq` by `rfl`), the restartable
servers' data directory and file system (`hraftDataDir`, `fsOf`, as the statement writes them), and
which program each machine of the machine lists runs: machine `0` the orchestrator, `1 + c` client
`c`, `1 + nc + k` server `k` (for the crash lists, server `k` at index `k` of `crashServers`, the
orchestrator and the clients at their indexes of `stableMachines`).
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace github_com.hashicorp.raft.examples.hraftnet

section fs
open NetFs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasFs

/-- A machine's Linux file system: the file extension's local state (as the statement writes it). -/
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

/-- The restartable servers' data directory (`rserver.DataDir`, the statement's `"/var/lib/hraft"`). -/
abbrev hraftDataDir : GoString := go!"/var/lib/hraft"

end fs

end github_com.hashicorp.raft.examples.hraftnet

namespace hraft_dist

section machines
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **The orchestrator's machine's program** (`machines`' first): `hraftnet`'s initialization, then
`hraftnet.Orch(d)`. -/
abbrev orchProg (d : Deployment) : Expr :=
  hraftnet.initialize' #() ;;
  App (Val (@! hraftnet.Orch)) (deploymentLit d)

open github_com.hashicorp.raft.examples in
/-- **Client `c`'s machine's program**: `hraftnet`'s initialization, then `hraftnet.Client(d, c)`. -/
abbrev clientProg (d : Deployment) (c : Nat) : Expr :=
  hraftnet.initialize' #() ;;
  App (App (Val (@! hraftnet.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.hashicorp.raft.examples in
/-- **Server `i`'s machine's program** (raft server `i + 1`, servers that never crash): `hraftnet`'s
initialization, then `hraftnet.Server(d, i)`. -/
abbrev serverProg (d : Deployment) (i : Nat) : Expr :=
  hraftnet.initialize' #() ;;
  App (App (Val (@! hraftnet.Server)) (deploymentLit d)) (Val #(W64 i))

open github_com.hashicorp.raft.examples in
/-- **Server `i`'s restartable machine's program** (raft server `i + 1`): `rserver`'s initialization,
then `rserver.ServerR(d, i, "/var/lib/hraft")`: the same expression at the first start and after
every crash. -/
abbrev rserverProg (d : Deployment) (i : Nat) : Expr :=
  hraftnet.rserver.initialize' #() ;;
  App (App (App (Val (@! hraftnet.rserver.ServerR)) (deploymentLit d)) (Val #(W64 i)))
    (Val #hraftnet.hraftDataDir)

/-- `machines` in terms of the three programs (the definitions agree by `rfl`). -/
theorem machines_eq (d : Deployment) (σ : Nat → state) :
    machines d σ = (orchProg d, σ 0) ::
      ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
       (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i)))) :=
  rfl

/-- `crashServers` in terms of `rserverProg` (by `rfl`). -/
theorem crashServers_eq (d : Deployment) (σ : Nat → state) :
    crashServers d σ =
      (List.range d.servers.length).map (fun i => (rserverProg d i, σ (1 + d.clients.length + i))) :=
  rfl

/-- `stableMachines` in terms of the programs (by `rfl`). -/
theorem stableMachines_eq (d : Deployment) (σ : Nat → state) :
    stableMachines d σ = (orchProg d, σ 0) ::
      (List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) :=
  rfl

theorem getElem?_map_range {α : Type _} (n i : Nat) (f : Nat → α) (a : α)
    (h : ((List.range n).map f)[i]? = some a) : i < n ∧ a = f i := by
  rw [List.getElem?_map] at h
  by_cases hi : i < n
  · rw [List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simpa using hi)] at h
    cases h

/-- **Machine `i` of the no-crash deployment**: the orchestrator, a client's or a server's. -/
theorem machines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (machines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) ∨
    (∃ k, k < d.servers.length ∧ i = 1 + d.clients.length + k ∧
      m = (serverProg d k, σ (1 + d.clients.length + k))) := by
  rw [machines_eq] at h
  cases i with
  | zero =>
    left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ i =>
    right
    simp only [List.getElem?_cons_succ] at h
    rw [List.getElem?_append] at h
    split at h
    · rename_i hi
      obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
      exact .inl ⟨i, hc, by omega, rfl⟩
    · rename_i hi
      simp only [List.length_map, List.length_range] at hi h
      obtain ⟨hk, rfl⟩ := getElem?_map_range _ _ _ _ h
      refine .inr ⟨i - d.clients.length, hk, by omega, ?_⟩
      congr 2 <;> omega

/-- **Crashing machine `i`**: server `i`'s restartable machine. -/
theorem crashServers_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (crashServers d σ)[i]? = some m) :
    i < d.servers.length ∧ m = (rserverProg d i, σ (1 + d.clients.length + i)) := by
  rw [crashServers_eq] at h
  exact getElem?_map_range _ _ _ _ h

/-- **Stable machine `i` of the crash deployment**: the orchestrator or a client's. -/
theorem stableMachines_getElem? (d : Deployment) (σ : Nat → state) (i : Nat) (m : Expr × state)
    (h : (stableMachines d σ)[i]? = some m) :
    (i = 0 ∧ m = (orchProg d, σ 0)) ∨
    (∃ c, c < d.clients.length ∧ i = 1 + c ∧ m = (clientProg d c, σ (1 + c))) := by
  rw [stableMachines_eq] at h
  cases i with
  | zero =>
    left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | succ i =>
    right
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨hc, rfl⟩ := getElem?_map_range _ _ _ _ h
    exact ⟨i, hc, by omega, rfl⟩

theorem machines_length (d : Deployment) (σ : Nat → state) :
    (machines d σ).length = 1 + d.clients.length + d.servers.length := by
  simp [machines_eq]; omega

end machines

end hraft_dist
end Perennial
