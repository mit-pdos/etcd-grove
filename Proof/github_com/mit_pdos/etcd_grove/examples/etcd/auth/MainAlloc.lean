/-
**The ghost state authkv's `Main` allocates before its member, with auth on** (2026-10-30).
Lean-first (no Rocq counterpart).

`ak_alloc`: `etcdstart.alloc1`'s allocation (the member's names, its storage registry, the raft
network with the directory `akDir id`) with the mode-`on` cluster and member
(`srvClusterBootOn_alloc`, `srvMemberBootOn_alloc`): what `startServer` takes (`memberBootOn`),
the client's `etcdKV` at the boot state (its first consistent index `0`, `SetUp`'s, and start log `[[], []]`, the watch's), which the history invariant is allocated at (`akHist_alloc`:
the boot state is admitted, `stateHistOk_boot`), and the client's view of the auth history at the
start (`authHistView … [srvAuthSt0]`, what `SetUp` takes).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Hist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAllocOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **What authkv's `Main` takes of the ghost state, for its member** (see the file header). -/
theorem ak_alloc (hne : mvcc.api.names_nonempty.law) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore [id] ctxs boot)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61) :
    ⊢ bootMarshal (GF := GF) [id] ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
        (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF) (σ₀ : KVState),
      ⌜γ.vs = [id] ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧ γn.N = srvNet γ ∧ γn.dir = akDir id ∧
        stateHistOk σ₀ ∧ changesOnce σ₀.changes ∧ ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.log0 = [[], []]⌝ ∗
      etcdstart.memberBootOn γ ctxs ρ E₀ Φs id ∗ netHttpOk γn id ∗ leasehttp.renewRegInv γn.rnw ∗
      etcdKV ρ.rd.kv σ₀ ∗ authHistView ρ.rd.kv [srvAuthSt0] := by
  have Hlow : uint.Z id % 2 ^ 16 ≠ 0 := Hbc.lowNz id (List.mem_singleton_self id)
  iintro #Hmarsh
  imod newServerNames_alloc (GF := GF) with ⟨%idx, %cok, %rev, Hidx, Hcok, Hrev⟩
  -- (R9, the `lean` merge) the stand-in's store name, any (`envAgree` does not read it)
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg, Hreg⟩
  have Hid0 : id ≠ W64 0 := by
    intro h; apply Hlow; rw [h]; decide
  let Φs : w64 → w64 → List w8 → GName → IProp GF := fun _ => srvFloorFacts idx.slog
  -- (#90 pg26, S7a) the lease mode `none`: no clock mirror to give
  ihave #Htie := leasetiming.clockTieXc_nonRev (GF := GF) .none (fun h => nomatch h) 0
  imod (srvClusterBootOn_alloc (GF := GF) [id] ctxs boot (fun _ => idx.slog) reg Hrb Hrb2 Hbc (by simp)
      (by simp) (by simpa using Hid0.symm) (au := true) (hwlau := fun _ => rfl)) $$ Htie Hmarsh
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, -, #Hsrl, #Hkv, #Hkvp, -, Hetcd, Hview, #Hcl, #H0, #Hpm, #Hrc,
      Hms, Hwns, Hpis, -⟩
  obtain ⟨hvs, hrule, hboot, hreg, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hlm, -, -, -, hau, hlt, hlr⟩ := Hγ
  -- (no-mode N3 m5a) an auth-on deployment (`au := true`): the client's half of the KV state is returned
  isimp only [hau, Bool.true_eq_false, _root_.and_false, ↓reduceIte] at Hetcd
  icases BigSepL.bigSepL_cons.1 $$ Hpis with ⟨#Hpi, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hms with ⟨⟨Hp, #Hkf, Hnb, Hsd⟩, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hwns with ⟨Hwn, -⟩
  imod (srvMemberBootOn_alloc (GF := GF) γ cnt γk id cok (fun h => by rw [hlm] at h; cases h)
      (fun h => by rw [hlm] at h; cases h)) $$ Hkv Hp [Hwn]
    with ⟨%ρ, %Hρ, #Hkvρ, Hsh, Hnk, Hlw, Hwt⟩
  · rw [hwn]; iexact Hwn
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hhist, hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  ihave #Hpi' : idPfxInv ρ.ids.gen ρ.ids.pfx $$ []
  · rw [hgen', hgen, hpfx]; iexact Hpi
  -- (R2c) the member's first key, its store's index registered, at its names
  ihave #Hkf' : idKeyFactAt ρ.ids.fs ρ.ids.key idx.slog $$ []
  · simp only [IdNames.key]; rw [hpfx, hinc', hfs', hfs]; iexact Hkf
  ihave #Hcl' : idClusterInv ρ.ids.issued ρ.ids.cnt ρ.ids.wn ρ.ids.fs ρ.ids.gen srvFloorFacts $$ []
  · rw [hiss', hcnt, hwn', hfs', hgen', hiss, hwn, hfs, hgen]; iexact Hcl
  -- (#90 R2) the member's tie to the cluster's KV-names pin, at its KV names (`kvCongr` to the cluster's)
  ihave #Hktie : srvKvTie γ ρ.rd.kv $$ []
  · iapply (srvKvTie_congr (γ := γ) hcg hau')
    iapply srvKvTie_of_pin
    iexact Hkvp
  imod (netNames_alloc (srvNet γ) (akDir id) (∅ : GMap w64 Unit) ⊤) with ⟨%γn, %Hγn, -, #HregN, #Hrnw0⟩
  ihave #Hrnw := leasehttp.renewRegInv_of_inv γn.rnw $$ Hrnw0
  ihave #Hnet := netHttpOk_single γn id
    (fun f hf => dirOne_member id _ f (by rw [Hγn.2] at hf; exact hf)) $$ HregN
  have hσ : stateHistOk (kvStateOf (kvModel γk (bootEntries γ.boot))) :=
    stateHistOk_boot γk [id] γ.boot
      (by rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ Hbc.boot) hlog
  have hσ1 : changesOnce (kvStateOf (kvModel γk (bootEntries γ.boot))).changes :=
    changesOnce_boot γk [id] γ.boot
      (by rw [hboot]; exact srvBootLogOk_of_BootLog _ _ _ Hbc.boot) hlog
  imodintro
  iexists γ, ρ, etcdstart.env₀ γm idx rev (srvApi.kvNx ρ.rd), Φs, γn, kvStateOf (kvModel γk (bootEntries γ.boot))
  iframe Hnet Hrnw
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hboot, Hγn.1, Hγn.2, hσ, hσ1, by rw [hc0', hc0], by rw [hlog', hlog]⟩
  isplitr [Hetcd Hview]
  · -- (#90 pg13) at the mode `none` no registration right
    ihave Hspn := etcdstart.spWand_of_ne (GF := GF) (γk := ρ.rd.kv) id (by rw [hklg', hlm]; intro h; cases h)
    iunfold etcdstart.memberBootOn
    simp only [etcdstart.env₀]
    rw [hiss', hcnt, hraft, hiss, hvs, hreg]
    rw [← srvPropMint_congr _ γk.ids ρ.ids (by rw [hiss', hiss])]
    rw [hcok]
    iframe Hnb Hsrl Hcl' Hpi' Hkf' Hpm Hrc Hsh Hidx Hcok Hrev Hnk Hlw Hkvρ Hktie Hwt Hsd Hreg Hspn
    isplitr
    · ipureintro
      exact ⟨rfl, by rw [hc0', hc0], by rw [hch', hch], by rw [hlog', hlog],
        hpfx, rfl, trivial,
        by rw [hklg', hlm]; exact lease.runCfg_none (GF := GF), (fun h => nomatch h), by rw [hau', hau],
        etcdstart.memberLtOk_of_kvCongr hcg (etcdstart.kvLtOk_of_eq hlt)⟩
    iunfold idNoZero
    rw [hiss', hiss]
    iexact H0
  rw [etcdKV_congr ρ.rd.kv γk hst]
  iframe Hetcd
  unfold authHistView
  rw [hhist]
  iexact Hview

end alloc

end etcd_auth
end EtcdGrove
end Perennial
