/-
**The ghost state a one-member example's `Main` allocates before its member** (2026-10-22, D33).
Lean-first (no Rocq counterpart). What putget's `putget_alloc` and watchkv's `watchkv_alloc` were,
once, at a peer-URL directory `dir`, with the raft network's allocation (each `Main`'s
`netNames_alloc`) inside.

`alloc1`: for the one-member cluster `{id}` and its bootstrap log (the node API's `BootLog` at the
contexts `ctxs`, each entry a conf change of id `0` the server takes, `bootCCOk`; the id's 16 low
bits not `0`), from `proto.Marshal`'s contract at the bootstrap log (`bootMarshal`, which
`StartNode` takes; 2026-10-27, the server port: until then `bootstrap`'s contract gave it),
everything the member's `NewServer` takes of the ghost state (`memberBoot`): the member's names
chosen before the call (`newServerNames_alloc`: the store's index names, its certificate map, the
revisions' map), with the stand-in apply environment `env₀` carrying them and the claimers' facts
at the member's prefix the server's (`srvFloorFact`); its storage registry, empty (until then
`newServer` allocated it); the cluster's resources over the node API (`srvClusterBoot_alloc`), the
member's names and share (`srvMemberBoot_alloc`); the raft network with the member's slot and the directory
`dir` (`netNames_alloc`); and the client's `etcdKV` at the bootstrap log's model.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAlloc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **What a one-member `Main` takes of the ghost state, for its member** (see the file header). -/
theorem alloc1W (hne : mvcc.api.names_nonempty.law) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore [id] ctxs boot)
    (dir : w64 → List GoString) (Hone : ∀ f, dir f ≠ [] → f = id)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (cret : Nat) (lm : lease.Mode) (m : lease.Mode)
    (hlg : lease.runCfg (GF := GF) lm m)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) [id] ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
        (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF),
      -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
      kvWlIs ρ.kv none ∗
      ⌜γ.vs = [id] ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ.rd.kv.log0 = [[], []] ∧
        ρ.rd.kv.cret = cret ∧ ρ.rd.kv.lm = lm ∧
        -- (#90 P3b packet B) a single-process server does not cap its TTLs
        ρ.rd.kv.lt.cap = false⌝ ∗
      memberBoot γ ctxs ρ E₀ Φs id m ∗ netHttpOk γn id ∗ leasehttp.renewRegInv γn.rnw ∗
      etcdKV ρ.rd.kv (kvModelSt ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  have Hlow : uint.Z id % 2 ^ 16 ≠ 0 := Hbc.lowNz id (List.mem_singleton_self id)
  iintro #Htie #Hmarsh
  imod newServerNames_alloc (GF := GF) with ⟨%γs, %cok, %rev, Hidx, Hcok, Hrev⟩
  -- (R9, the `lean` merge) the stand-in's store name, any (`envAgree` does not read it)
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  -- the member's storage registry, its `bootstrap`'s to join
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg, Hreg⟩
  have Hid0 : id ≠ W64 0 := by
    intro h; apply Hlow; rw [h]; decide
  let Φs : w64 → w64 → List w8 → GName → IProp GF := fun _ => srvFloorFacts γs.slog
  imod (srvClusterBoot_alloc (GF := GF) [id] ctxs boot (fun _ => γs.slog) reg Hrb Hrb2 Hbc (by simp)
      (by simp) (by simpa using Hid0.symm) cret lm (idPfxOf (W16 (uint.Z id)))
      [idPfxOf (W16 (uint.Z id))] (fun _ => ⟨List.mem_singleton_self _, (by simp)⟩) (clk := clk))
      $$ Htie Hmarsh
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %HnoSnap, #Hsrl, #Hkv, #Hpin, #Hkvp, Hetcd, #Hcl, #H0, #Hpm, #Hrc,
      Hms, Hwns, Hpis, Hspr⟩
  obtain ⟨hvs, hrule, hboot, hreg, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hkr, hklg, hgp, hgps, hau, hlt, hcapk⟩ := Hγ
  icases BigSepL.bigSepL_cons.1 $$ Hspr with ⟨Hspr, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hpis with ⟨#Hpi, -⟩
  have HnoSnap : ¬ clusterNoSnap γ.cl := fun h => Bool.false_ne_true (HnoSnap.1 h)
  icases BigSepL.bigSepL_cons.1 $$ Hms with ⟨Hm, -⟩
  icases srvBootRow_unbundle γ cnt fs [id] ctxs id _ $$ Hm with ⟨Hp, #Hkf, Hnb, Hsd⟩
  icases BigSepL.bigSepL_cons.1 $$ Hwns with ⟨Hwn, -⟩
  -- (lease-mono3 step 2) one member: the grant prefixes its own
  -- (one-spec M1, decision 3) the cluster's rows at the cluster's KV names, for the member's bundle
  ihave #Hclk : idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts $$ []
  · rw [hiss, hwn, hfs, hgen]; iexact Hcl
  ihave #Hpik : idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) $$ []
  · rw [hgen]; iexact Hpi
  ihave #Hkfk : idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), 0) γs.slog $$ []
  · rw [hfs]; iexact Hkf
  ihave #H0k : idNoZero γk.ids $$ []
  · iunfold idNoZero; rw [hiss]; iexact H0
  imod (srvMemberBoot_alloc (GF := GF) γ cnt γk id cok γs.slog
      (fun _ => by rw [hgps]; exact List.mem_singleton_self _)
      (fun _ => ⟨by rw [hgp, hgps]; exact List.mem_singleton_self _,
        by rw [hgps]; exact (by simp)⟩)) $$ Hkv Hclk Hpik Hkfk H0k Hp [Hwn]
    with ⟨%ρ, %Hρ, #Hkvρ, Hnk, Hlw, Hmem⟩
  · rw [hwn]; iexact Hwn
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, -, hkr', hklg', hwn', hfs', hinc',
    hgen', hkcg, hau'⟩ := Hρ
  -- (R2c) the member's first key, its store's index registered, at its names
  icases idutil.idMember_elim ρ.ids γs.slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hcl', #Hpi', #Hkf', #H0', Hsh, Hwt⟩
  -- the raft network; (2026-10-24, rafthttp stage 6d) one member: no other member's hosts to
  -- register (until then the member's slot)
  imod (netNames_alloc (srvNet γ) dir (∅ : GMap w64 Unit) ⊤) with ⟨%γn, %Hγn, -, #HregN, #Hrnw0⟩
  ihave #Hrnw := leasehttp.renewRegInv_of_inv γn.rnw $$ Hrnw0
  ihave #Hnet := netHttpOk_single γn id
    (fun f hf => Hone f (by rw [Hγn.2] at hf; exact hf)) $$ HregN
  imodintro
  iexists γ, ρ, env₀ γm γs rev (srvApi.kvNx ρ.rd), Φs, γn
  iframe Hnet Hrnw
  isplitr
  · simp only [ReqNames.kv]; rw [kvWlIs_congr hkcg.wlg]; iexact Hpin
  isplitr
  · ipureintro
    exact ⟨hvs, hrule, hboot, Hγn.1, Hγn.2, by rw [hlog', hlog],
      by rw [hkr', hkr], by rw [hklg', hklg],
      by first | (rw [hkcg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcapk]; rfl) | (rw [← hkcg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcapk]; rfl)⟩
  -- (#90 pg13) the member's registration right, the cluster's
  ihave Hspr := spWand_of_kvCongr id hkcg $$ Hspr
  -- (#90 R2) the member's tie to the cluster's KV-names pin
  ihave #Hktie : srvKvTie ρ.rd.raft.raft ρ.rd.kv $$ []
  · rw [hraft]; iapply (srvKvTie_congr hkcg); iapply srvKvTie_of_pin; iExactEq Hkvp; rfl
  iunfold memberBoot
  simp only [env₀]
  rw [hiss', hcnt, hraft, hiss, hvs, hreg]
  rw [← srvPropMint_congr _ γk.ids ρ.ids (by rw [hiss', hiss])]
  rw [← hboot, etcdKV_congr ρ.rd.kv γk hst,
    show kvModelSt ρ.rd.kv (bootEntries γ.boot) = kvModelSt γk (bootEntries γ.boot) by
      unfold kvModelSt kvLeases kvModel kvFold; rw [hc0', hch', hlog']]
  rw [hcok]
  iframe Hnb Hsrl Hcl' Hpi' Hkf' Hpm Hrc Hsh Hidx Hcok Hrev Hnk Hlw Hkvρ Hktie Hwt Hetcd Hsd Hreg Hspr
  isplitr
  · ipureintro
    exact ⟨rfl, by rw [hc0', hc0], by rw [hch', hch], by rw [hlog', hlog],
      hpfx, rfl, trivial, by rw [hklg', hklg]; exact hlg, by rw [hau', hau],
        memberLtOk_of_kvCongr hkcg (kvLtOk_of_eq hlt)⟩
  isplitr
  · ipureintro; exact HnoSnap
  iexact H0'

/-- **What a one-member `Main` takes of the ghost state, for its member** (`alloc1W` without the
workload pin). -/
theorem alloc1 (hne : mvcc.api.names_nonempty.law) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore [id] ctxs boot)
    (dir : w64 → List GoString) (Hone : ∀ f, dir f ≠ [] → f = id)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (cret : Nat) (lm : lease.Mode) (m : lease.Mode)
    (hlg : lease.runCfg (GF := GF) lm m)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) [id] ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
        (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF),
      ⌜γ.vs = [id] ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ.rd.kv.log0 = [[], []] ∧
        ρ.rd.kv.cret = cret ∧ ρ.rd.kv.lm = lm ∧ ρ.rd.kv.lt.cap = false⌝ ∗
      memberBoot γ ctxs ρ E₀ Φs id m ∗ netHttpOk γn id ∗ leasehttp.renewRegInv γn.rnw ∗
      etcdKV ρ.rd.kv (kvModelSt ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  iintro #Htie #Hmarsh
  imod (alloc1W hne id ctxs boot Hbc dir Hone Hrb Hrb2 cret lm m hlg clk) $$ Htie Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, -, H⟩
  imodintro
  iexists γ, ρ, E₀, Φs, γn
  iexact H

/-- **`alloc1` at KV names that grant no lease** (its post before the lease-grant plan's 2.3: the
clients' half of the KV state returned). -/
theorem alloc1_falseW (hne : mvcc.api.names_nonempty.law) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore [id] ctxs boot)
    (dir : w64 → List GoString) (Hone : ∀ f, dir f ≠ [] → f = id)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (cret : Nat := 0) :
    ⊢ bootMarshal (GF := GF) [id] ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
        (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF),
      kvWlIs ρ.kv none ∗
      ⌜γ.vs = [id] ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ.rd.kv.log0 = [[], []] ∧
        ρ.rd.kv.cret = cret⌝ ∗
      memberBoot γ ctxs ρ E₀ Φs id ∗ netHttpOk γn id ∗ leasehttp.renewRegInv γn.rnw ∗
      etcdKV ρ.rd.kv (kvModelSt ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  have h := alloc1W (GF := GF) hne id ctxs boot Hbc dir Hone Hrb Hrb2 cret .none
    .none lease.runCfg_none
  iintro #Hmarsh
  -- (#90 pg26, S7a) the lease mode `none`: no mirror to give
  ihave #Htie := leasetiming.clockTieXc_nonRev (GF := GF) .none (fun h => nomatch h) 0
  imod h $$ Htie Hmarsh with ⟨%γ, %ρ, %E₀, %Φs, %γn, #Hpin, %Hal, Hmb, Hnet, Hrnw, Hetcd⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := Hal
  imodintro
  iexists γ, ρ, E₀, Φs, γn
  iframe Hpin Hmb Hnet Hrnw Hetcd
  ipureintro
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `alloc1_falseW` without the workload pin. -/
theorem alloc1_false (hne : mvcc.api.names_nonempty.law) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore [id] ctxs boot)
    (dir : w64 → List GoString) (Hone : ∀ f, dir f ≠ [] → f = id)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (cret : Nat := 0) :
    ⊢ bootMarshal (GF := GF) [id] ctxs (LogEntry.toEntries boot 0) ={⊤}=∗
      ∃ (γ : SrvRaft) (ρ : ReqNames) (E₀ : apply.AEnv GF)
        (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF),
      ⌜γ.vs = [id] ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ.rd.kv.log0 = [[], []] ∧
        ρ.rd.kv.cret = cret⌝ ∗
      memberBoot γ ctxs ρ E₀ Φs id ∗ netHttpOk γn id ∗ leasehttp.renewRegInv γn.rnw ∗
      etcdKV ρ.rd.kv (kvModelSt ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  iintro #Hmarsh
  imod (alloc1_falseW hne id ctxs boot Hbc dir Hone Hrb Hrb2 cret) $$ Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, -, H⟩
  imodintro
  iexists γ, ρ, E₀, Φs, γn
  iexact H

end alloc

end etcdstart
end EtcdGrove
end Perennial
