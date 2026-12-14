/-
**The ghost state a three-member example's `Main` allocates before its members** (2026-10-22, D33).
Lean-first (no Rocq counterpart). What putget3's `putget3_alloc`, linkv3's and linkv3p's
`cluster3_alloc` were, once, at a peer-URL directory `dir`.

`alloc3`: for the three-member cluster of the members' ids `id₁ id₂ id₃`, its peers `ps` in
`bootstrap`'s order (sorted; a permutation of the ids, 2026-11-03, the final whole-`bootOk` review's
S1: until then the ids in the members' order, which is not `bootstrap`'s) and its bootstrap
log (the node API's `BootLog` at the contexts `ctxs`, `bootCCOk`; the ids' 16 low bits distinct and
not `0`, D21e (A)): each member's names chosen before its `NewServer` (`newServerNames_alloc`) and
its storage registry (2026-10-27, the server port: the server's `SrvRaft` names one registry, so each
member's names are the cluster's with its own registry, `{γ with reg}`), the claimers' facts at each member's
prefix that member's (`srvFloorFact` of its stand-in environment; the prefixes are distinct); the
cluster's resources once (`srvClusterBoot_alloc`, from `proto.Marshal`'s contract `bootMarshal`), each
member's names and share (`srvMemberBoot_alloc`, `memberBoot_of`); the raft network with the
directory `dir` (`netNames_alloc`), its HTTP side ready for each member (2026-10-24, rafthttp stage
6d; until then a slot per member: `netHttp_reserve3`, each peer address reserved for the raft
protocol from the program start's right); and the client's `etcdKV` at the bootstrap log's
model, at the first member's names, the others' KV names agreeing with them in state variable,
and their KV models one (the cluster's `etcdKV`, D21 M4: an invariant over it allocated
at one member's names is every member's).

The lease mode (lease-mono3, 2026-11-06, `notes/lease-mono3-plan.md`, Scope §1; `alloc1`'s shape):
the cluster's KV names in the mode `lm`, each member booted in it (`memberBoot … lm`, under
`lease.runCfg lm lm`), and the client's `etcdKV` in every mode (#90, ledger 2026-12-08, step 3: until then in
the mode `none` only). (Step 2, 2026-11-14, "Step 2 Scope": until then the scope
premise `lm ≠ .revocable`) The cluster's grant prefixes are the members' (`idPfxsOf ps`), and in
the revocable mode the members' ids are apart (`leaseIdsApart`: distinct in their 15 low bits), so
that their lease ids never collide (`kvPfxOk`, `issues/etcd-lease-id-mask-member-prefix.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
import all Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes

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

/-- The three prefixes are distinct. -/
theorem pfx_ne (id₁ id₂ id₃ : w64) (Hlow : ([id₁, id₂, id₃].map (fun id => uint.Z id % 2 ^ 16)).Nodup)
    (Hlow0 : ∀ id ∈ [id₁, id₂, id₃], uint.Z id % 2 ^ 16 ≠ 0) :
    idPfxOf (W16 (uint.Z id₁)) ≠ idPfxOf (W16 (uint.Z id₂)) ∧
    idPfxOf (W16 (uint.Z id₁)) ≠ idPfxOf (W16 (uint.Z id₃)) ∧
    idPfxOf (W16 (uint.Z id₂)) ≠ idPfxOf (W16 (uint.Z id₃)) := by
  have h := (idPfxsOf_ok [id₁, id₂, id₃] Hlow Hlow0).1
  simp only [idPfxsOf, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false] at h
  refine ⟨fun e => h.1 (Or.inl e), fun e => h.1 (Or.inr e), fun e => h.2.1 e⟩

/-- The three ids are distinct. -/
theorem id_ne (id₁ id₂ id₃ : w64) (Hlow : ([id₁, id₂, id₃].map (fun id => uint.Z id % 2 ^ 16)).Nodup)
    (Hlow0 : ∀ id ∈ [id₁, id₂, id₃], uint.Z id % 2 ^ 16 ≠ 0) :
    id₁ ≠ id₂ ∧ id₁ ≠ id₃ ∧ id₂ ≠ id₃ := by
  obtain ⟨h1, h2, h3⟩ := pfx_ne id₁ id₂ id₃ Hlow Hlow0
  exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩

/-- No id is `0`. -/
theorem id_nz (id₁ id₂ id₃ : w64) (Hlow : ([id₁, id₂, id₃].map (fun id => uint.Z id % 2 ^ 16)).Nodup)
    (Hlow0 : ∀ id ∈ [id₁, id₂, id₃], uint.Z id % 2 ^ 16 ≠ 0) :
    ∀ id ∈ [id₁, id₂, id₃], id ≠ W64 0 := by
  intro id hid e
  apply Hlow0 id hid
  rw [e]; decide

/-! The cluster's invariants do not read the storage registry's name (2026-10-27, the server
port): at `{γ with reg}` they are those at `γ`. -/

theorem srvRaftLogInv_reg (γ : SrvRaft) (r : GName) :
    srvRaftLogInv (GF := GF) (⟨γ, [], W64 0⟩ : ServerRaftNames) ⊢
      srvRaftLogInv ⟨{ γ with reg := r }, [], W64 0⟩ := BI.entails_refl

theorem kvInv_reg (γ : SrvRaft) (r : GName) (γk : KVNames) :
    kvInv (GF := GF) (⟨γ, [], W64 0⟩ : ServerRaftNames) γk ⊢
      kvInv ⟨{ γ with reg := r }, [], W64 0⟩ γk := BI.entails_refl

theorem srvPropMint_reg (γ : SrvRaft) (r : GName) (ids : IdNames) :
    srvPropMint (GF := GF) (⟨γ, [], W64 0⟩ : ServerRaftNames) ids ⊢
      srvPropMint ⟨{ γ with reg := r }, [], W64 0⟩ ids := BI.entails_refl

theorem srvRdCtxInv_reg (γ : SrvRaft) (r : GName) (issued : GName) :
    srvRdCtxInv (GF := GF) (⟨γ, [], W64 0⟩ : ServerRaftNames) issued ⊢
      srvRdCtxInv ⟨{ γ with reg := r }, [], W64 0⟩ issued := BI.entails_refl

/-- **`memberBoot` from the allocations**, for one member (the common step of `alloc3`), at the
cluster's names `γ` with the member's own storage registry `reg` (2026-10-27, the server port: the
server's `SrvRaft` names one registry, and each member's `bootstrap` joins its own; the cluster's
invariants do not read it, so they hold at `{γ with reg}` as at `γ`). -/
theorem memberBoot_ofK {N : Prop} (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (reg : GName)
    (issued cnt wn fs gen : GName) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen)
    (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    -- (lease-mono3, 2026-11-06, Scope §1) the cluster's lease mode `lm`; (step 2, 2026-11-14;
    -- until then `lm ≠ .revocable`) in the revocable mode the member's prefix one of the cluster's
    -- grant prefixes, which meet their condition (`kvPfxOk`)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm N)
    (Hklg : γk.lm = lm) (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode
    (Hns : ¬ clusterNoSnap γ.cl) (n : Nat)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) :
    ⊢ srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) -∗
      idClusterInv issued cnt wn fs gen srvFloorFacts -∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) -∗
      srvPropMint ⟨γ, [], W64 0⟩ γk.ids -∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued -∗
      kvInv ⟨γ, [], W64 0⟩ γk -∗ srvKvPin γ γk -∗
      ((idPfxOf (W16 (uint.Z id)), n) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
        idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), n) x ∗
        (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
          nodeVacant γ.cl id) ∗
        ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) -∗
      idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), n) -∗
      ghostMapAuth reg 1 (∅ : GMap Loc MemStorNamesRec) -∗
      srvApi.newServerStoreFreshA γs -∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit) -∗
      -- (etcd-dist D7) its prefix's generators' facts, on its machine
      idPfxInv gen (idPfxOf (W16 (uint.Z id))) -∗
      -- (#90 pg12, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ==∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk ∧ ρ.ids.gen = γk.ids.gen⌝ ∗
        memberBoot { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt N := by
  subst Hx
  iintro #Hsrl #Hcl #H0 #Hpm #Hrc #Hkv #Hkvp ⟨Hp, #Hkf, Hnb, Hsd⟩ Hwt0 Hreg Hidx Hcok Hrev #Hpi Hsp
  ihave #Hkv' := kvInv_reg γ reg γk $$ Hkv
  -- (one-spec M1, decision 3) the cluster's rows at the cluster's KV names, for the member's bundle
  ihave #Hclk : idClusterInv γk.ids.issued cnt γk.ids.wn γk.ids.fs γk.ids.gen srvFloorFacts $$ []
  · rw [Hiss, Hwn, Hfs, Hgen]; iexact Hcl
  ihave #Hpik : idPfxInv γk.ids.gen (idPfxOf (W16 (uint.Z id))) $$ []
  · rw [Hgen]; iexact Hpi
  ihave #Hkfk : idKeyFactAt γk.ids.fs (idPfxOf (W16 (uint.Z id)), n) γs.slog $$ []
  · rw [Hfs]; iexact Hkf
  ihave #H0k : idNoZero γk.ids $$ []
  · iunfold idNoZero; rw [Hiss]; iexact H0
  imod (srvMemberBoot_allocK (GF := GF) { γ with reg := reg } cnt γk id cok γs.slog n
    (fun h => hpfx (Hklg.symm.trans h)) hpo) $$ Hkv' Hclk Hpik Hkfk H0k Hp
    [Hwt0] with ⟨%ρ, %Hρ, #Hkvρ, Hnk, Hlw, Hmem⟩
  · rw [Hwn]; iexact Hwt0
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  icases idutil.idMember_elim ρ.ids γs.slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hcl', #Hpi', #Hkf', #H0', Hsh, Hwt⟩
  -- (#90 pg12) the registration right at the member's KV names (the cluster's lease timing names, `kvCongr`)
  ihave Hsp : ⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id $$ [Hsp]
  · iintro %h
    have hsp : spRight (GF := GF) ρ.rd.kv id = spRight γk id := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt'⟩ := hcg
      unfold spRight; rw [hlt']
    rw [hsp]
    iapply Hsp
    ipureintro; rw [← Hklg, ← hklg']; exact h
  imodintro
  iexists ρ
  isplitr
  · ipureintro; exact ⟨hst, hc0', hch', hlog', ⟨hst, hc0', hch', hlog', hrl', hcr'⟩, hcg, hgen'⟩
  -- (#90 R2) the member's tie to the cluster's KV-names pin, at its KV names (`kvCongr` to the cluster's)
  ihave #Hktie : srvKvTie { γ with reg := reg } ρ.rd.kv $$ []
  · iapply (srvKvTie_congr (γ := { γ with reg := reg }) hcg)
    iapply srvKvTie_of_pin
    have e : srvKvPin (GF := GF) { γ with reg := reg } γk = srvKvPin γ γk := rfl
    rw [e]; iexact Hkvp
  iunfold memberBoot
  simp only [env₀]
  rw [hiss', hcnt, hraft, Hiss]
  rw [← srvPropMint_congr _ γk.ids ρ.ids (by rw [hiss', Hiss])]
  ihave #Hsrl' := srvRaftLogInv_reg γ reg $$ Hsrl
  ihave #Hpm' := srvPropMint_reg γ reg γk.ids $$ Hpm
  ihave #Hrc' := srvRdCtxInv_reg γ reg issued $$ Hrc
  ihave Hnb' : nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ raftState γ.cl id RaftState.init ∗
      nodeVacant γ.cl id $$ [Hnb]
  · rw [Hvs]; iexact Hnb
  rw [hcok]
  iframe Hnb' Hsrl' Hcl' Hpi' Hkf' Hpm' Hrc' Hsh Hidx Hcok Hrev Hnk Hlw Hkvρ Hktie Hwt Hsd Hreg Hsp
  isplitr
  · ipureintro
    refine ⟨rfl, by rw [hc0', Hc0], by rw [hch', Hch], by rw [hlog', Hlog],
      hpfx, ?_, trivial,
      (by rw [hklg', Hklg]; exact hrun), by rw [hau', Hau], memberLtOk_of_kvCongr hcg Hlt⟩
    rw [hpfx]; exact HΦ
  isplitr
  · ipureintro; exact Hns
  iexact H0'

/-- **`memberBoot` from the allocations, at the prefix's first key** (`memberBoot_ofK` at the incarnation `0`). -/
theorem memberBoot_of {N : Prop} (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8)) (reg : GName)
    (issued cnt wn fs gen : GName) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (id : w64) (γm : mvcc.api.MvccName) (γs : srvApi.KVSNames) (cok rev : GName) (x : GName)
    (Hx : x = γs.slog)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen)
    (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []]) (Hau : γk.au = false)
    (Hvs : γ.vs = ps)
    -- (lease-mono3, 2026-11-06, Scope §1) the cluster's lease mode `lm`; (step 2, 2026-11-14;
    -- until then `lm ≠ .revocable`) in the revocable mode the member's prefix one of the cluster's
    -- grant prefixes, which meet their condition (`kvPfxOk`)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm N)
    (Hklg : γk.lm = lm) (hpfx : lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (hpo : kvPfxOk γk)
    (HΦ : Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) γs.slog)
    -- (auth-lease S4, 2026-11-16) the cluster outside raft's no-snapshot mode
    (Hns : ¬ clusterNoSnap γ.cl)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt) :
    ⊢ srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) -∗
      idClusterInv issued cnt wn fs gen srvFloorFacts -∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) -∗
      srvPropMint ⟨γ, [], W64 0⟩ γk.ids -∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued -∗
      kvInv ⟨γ, [], W64 0⟩ γk -∗ srvKvPin γ γk -∗
      ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
        idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) x ∗
        (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
          nodeVacant γ.cl id) ∗
        ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) -∗
      idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0) -∗
      ghostMapAuth reg 1 (∅ : GMap Loc MemStorNamesRec) -∗
      srvApi.newServerStoreFreshA γs -∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit) -∗
      -- (etcd-dist D7) its prefix's generators' facts, on its machine
      idPfxInv gen (idPfxOf (W16 (uint.Z id))) -∗
      -- (#90 pg12, S6-b (1)) in the revocable mode its registration right as the claims' spender
      (⌜lm = .revocable⌝ -∗ spRight γk id) ==∗
      ∃ ρ : ReqNames, ⌜ρ.rd.kv.st = γk.st ∧ ρ.rd.kv.c0 = γk.c0 ∧ ρ.rd.kv.ch0 = γk.ch0 ∧
        ρ.rd.kv.log0 = γk.log0 ∧ kvSame ρ.rd.kv γk ∧ kvCongr ρ.rd.kv γk⌝ ∗
        memberBoot { γ with reg := reg } ctxs ρ (env₀ γm γs rev (srvApi.kvNx ρ.rd)) Φs id
          lm lt N := by
  iintro #H1 #H2 #H3 #H4 #H5 #H6 #H7 Hs Hw Hr Hi Hc Hv #Hp Hsp
  imod (memberBoot_ofK γ ps ctxs reg issued cnt wn fs gen γk Φs id γm γs cok rev x Hx Hiss Hwn Hfs Hgen Hc0 Hch
    Hlog Hau Hvs lm hrun Hklg hpfx hpo HΦ Hns 0 lt Hlt) $$ H1 H2 H3 H4 H5 H6 H7 Hs Hw Hr Hi Hc Hv Hp Hsp with ⟨%ρ, %Hρ, Hmb⟩
  imodintro
  iexists ρ
  iframe Hmb
  ipureintro
  exact ⟨Hρ.1, Hρ.2.1, Hρ.2.2.1, Hρ.2.2.2.1, Hρ.2.2.2.2.1, Hρ.2.2.2.2.2.1⟩

/-- **The cluster's ghost state, from the peers' unregistered HTTP protocols** (`alloc3`'s
allocation, on the start bundles' pieces; until hub step 7's steps 7-8 also used directly by the
partition and restart examples and `cluster3`, which do not yet take the bundles). -/
private theorem alloc3Http (hne : mvcc.api.names_nonempty.law) (id₁ id₂ id₃ : w64) (ps : List w64) (hperm : ps.Perm [id₁, id₂, id₃])
    (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString)
    -- (2026-10-24, rafthttp stage 6d) the directory's hosts the three peer addresses, no member `0`
    (a₁ a₂ a₃ : GoString) (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h = a₁ ∨ h = a₂ ∨ h = a₃)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    -- (lease-mono3, 2026-11-06, Scope §1, `alloc1`'s) the cluster's lease mode; (step 2,
    -- 2026-11-14; until then `lm ≠ .revocable`) in the revocable mode the members' ids apart
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart [id₁, id₂, id₃])
    -- (2026-11-05, the compactor's three-member stage) the compaction mode and the cluster's
    -- retention (any at retention `0`: compactions only a client's)
    (cret : Nat := 0)
    -- (#90 pg26, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    -- (2026-10-24, rafthttp stage 6d) the program start's HTTP rights of the peer addresses
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      (netAddrFree (GF := GF) a₁ ∗ http.proxyOk (GF := GF) a₁) -∗
      (netAddrFree (GF := GF) a₂ ∗ http.proxyOk (GF := GF) a₂) -∗
      (netAddrFree (GF := GF) a₃ ∗ http.proxyOk (GF := GF) a₃) ={⊤}=∗
      ∃ (γ : SrvRaft) (reg₁ reg₂ reg₃ : GName) (ρ₁ ρ₂ ρ₃ : ReqNames)
        (E₁ E₂ E₃ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF),
      -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction, at each member's names
      (kvWlIs ρ₁.kv none ∗ kvWlIs ρ₂.kv none ∗ kvWlIs ρ₃.kv none) ∗
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ₁.rd.kv.log0 = [[], []] ∧
        ρ₂.rd.kv.st = ρ₁.rd.kv.st ∧ ρ₃.rd.kv.st = ρ₁.rd.kv.st ∧
        kvModel ρ₂.rd.kv = kvModel ρ₁.rd.kv ∧ kvModel ρ₃.rd.kv = kvModel ρ₁.rd.kv ∧
        ρ₂.rd.kv.log0 = [[], []] ∧ ρ₃.rd.kv.log0 = [[], []] ∧
        kvSame ρ₂.rd.kv ρ₁.rd.kv ∧ kvSame ρ₃.rd.kv ρ₁.rd.kv ∧
        ρ₁.rd.kv.cret = cret ∧
        -- (#90 P3b packet B) the members do not cap their TTLs
        ρ₁.rd.kv.lt.cap = false ∧ ρ₂.rd.kv.lt.cap = false ∧ ρ₃.rd.kv.lt.cap = false⌝ ∗
      -- (lease 7(b) Phase B) every listed peer URL answering the raft protocol
      peerAddrsOk γn ∗
      memberBoot { γ with reg := reg₁ } ctxs ρ₁ E₁ Φs id₁ lm ∗
      (netHttpOk γn id₁ ∗ (http.httpAddrFree a₁ ∗ http.httpProtoAtG a₁ (raftProto (netRh γn)))) ∗
      memberBoot { γ with reg := reg₂ } ctxs ρ₂ E₂ Φs id₂ lm ∗
      (netHttpOk γn id₂ ∗ (http.httpAddrFree a₂ ∗ http.httpProtoAtG a₂ (raftProto (netRh γn)))) ∗
      memberBoot { γ with reg := reg₃ } ctxs ρ₃ E₃ Φs id₃ lm ∗
      (netHttpOk γn id₃ ∗ (http.httpAddrFree a₃ ∗ http.httpProtoAtG a₃ (raftProto (netRh γn)))) ∗
      etcdKV ρ₁.rd.kv (kvModelSt ρ₁.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  have Hlow : ([id₁, id₂, id₃].map (fun id => uint.Z id % 2 ^ 16)).Nodup :=
    (hperm.map _).nodup_iff.1 Hbc.lowNodup
  have Hlow0 : ∀ id ∈ [id₁, id₂, id₃], uint.Z id % 2 ^ 16 ≠ 0 :=
    fun id hid => Hbc.lowNz id (hperm.mem_iff.2 hid)
  obtain ⟨hn12, hn13, hn23⟩ := id_ne id₁ id₂ id₃ Hlow Hlow0
  obtain ⟨hp12, hp13, hp23⟩ := pfx_ne id₁ id₂ id₃ Hlow Hlow0
  have Hnz := id_nz id₁ id₂ id₃ Hlow Hlow0
  iintro #Htie #Hmarsh Hf₁ Hf₂ Hf₃
  imod newServerNames_alloc (GF := GF) with ⟨%idx₁, %cok₁, %rev₁, Hidx₁, Hcok₁, Hrev₁⟩
  imod newServerNames_alloc (GF := GF) with ⟨%idx₂, %cok₂, %rev₂, Hidx₂, Hcok₂, Hrev₂⟩
  imod newServerNames_alloc (GF := GF) with ⟨%idx₃, %cok₃, %rev₃, Hidx₃, Hcok₃, Hrev₃⟩
  -- (R9, the `lean` merge) the stand-ins' store name, any (`envAgree` does not read it)
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  -- each member's storage registry, its `bootstrap`'s to join
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg₁, Hreg₁⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg₂, Hreg₂⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%reg₃, Hreg₃⟩
  let Φs : w64 → w64 → List w8 → GName → IProp GF := fun p =>
    if p = idPfxOf (W16 (uint.Z id₁)) then srvFloorFacts idx₁.slog
    else if p = idPfxOf (W16 (uint.Z id₂)) then srvFloorFacts idx₂.slog
    else srvFloorFacts idx₃.slog
  have HΦ₁ : Φs (idPfxOf (W16 (uint.Z id₁))) = srvFloorFacts (GF := GF) idx₁.slog := by
    simp only [Φs, if_true]
  have HΦ₂ : Φs (idPfxOf (W16 (uint.Z id₂))) = srvFloorFacts (GF := GF) idx₂.slog := by
    simp only [Φs, Ne.symm hp12, if_false, if_true]
  have HΦ₃ : Φs (idPfxOf (W16 (uint.Z id₃))) = srvFloorFacts (GF := GF) idx₃.slog := by
    simp only [Φs, Ne.symm hp13, Ne.symm hp23, if_false]
  -- (R2c) each member's first key registers its store's index
  let xs : w64 → GName := fun p =>
    if p = idPfxOf (W16 (uint.Z id₁)) then idx₁.slog
    else if p = idPfxOf (W16 (uint.Z id₂)) then idx₂.slog else idx₃.slog
  have Hx₁ : xs (idPfxOf (W16 (uint.Z id₁))) = idx₁.slog := by simp only [xs, if_true]
  have Hx₂ : xs (idPfxOf (W16 (uint.Z id₂))) = idx₂.slog := by
    simp only [xs, Ne.symm hp12, if_false, if_true]
  have Hx₃ : xs (idPfxOf (W16 (uint.Z id₃))) = idx₃.slog := by
    simp only [xs, Ne.symm hp13, Ne.symm hp23, if_false]
  -- the peers `ps`, in `bootstrap`'s (sorted) order, a permutation of the members' ids
  -- (2026-11-03, the final whole-`bootOk` review's S1)
  imod (srvClusterBoot_alloc (GF := GF) ps ctxs boot xs reg₁ Hrb Hrb2 Hbc
      (hperm.nodup_iff.2 (by simp [hn12, hn13, hn23]))
      (fun h => by rw [h] at hperm; exact absurd hperm.length_eq (by simp))
      (fun h => Hnz _ (hperm.subset h) rfl) cret lm (idPfxOf (W16 (uint.Z id₁)))
      (idPfxsOf [id₁, id₂, id₃]) (gpsOk_of_apart lm _ id₁ (by simp) hap) (clk := clk)) $$ Htie Hmarsh
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %HnoSnap, #Hsrl, #Hkv, #Hpin, #Hkvp, Hetcd, #Hcl, #H0, #Hpm, #Hrc,
      Hms, Hwns, Hpis, Hspr⟩
  obtain ⟨hvs, hrule, hboot, hreg, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hkr, hklg, hgp, hgps, hau, hlt, hcapk⟩ := Hγ
  ihave Hpis' := (BigSepL.bigSepL_perm hperm).1 $$ Hpis
  icases Hpis' with ⟨#Hpi₁, #Hpi₂, #Hpi₃, -⟩
  -- (#90 pg13) each member's registration right, the cluster's
  ihave Hspr' := (BigSepL.bigSepL_perm hperm).1 $$ Hspr
  icases Hspr' with ⟨Hsr₁, Hsr₂, Hsr₃, -⟩
  ihave Hsr₁ := spWand_intro id₁ (lm = .revocable) $$ Hsr₁
  ihave Hsr₂ := spWand_intro id₂ (lm = .revocable) $$ Hsr₂
  ihave Hsr₃ := spWand_intro id₃ (lm = .revocable) $$ Hsr₃
  have HnoSnap : ¬ clusterNoSnap γ.cl := fun h => Bool.false_ne_true (HnoSnap.1 h)
  -- (lease-mono3 step 2) the cluster's names meet the grant prefixes' condition, each member's
  -- prefix one of them
  have hpo : kvPfxOk γk :=
    kvPfxOk_of_apart γk [id₁, id₂, id₃] id₁ (by simp) hgp hgps (fun h => hap (hklg ▸ h))
  have hmem : ∀ id ∈ [id₁, id₂, id₃], lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps :=
    fun id hid _ => by rw [hgps]; exact idPfxOf_mem_idPfxsOf _ id hid
  ihave Hms' := (BigSepL.bigSepL_perm hperm).1 $$ Hms
  ihave Hwns' := (BigSepL.bigSepL_perm hperm).1 $$ Hwns
  icases Hms' with ⟨Hm₁, Hm₂, Hm₃, -⟩
  ihave Hu₁ := srvBootRow_unbundle γ cnt fs ps ctxs id₁ _ $$ Hm₁
  ihave Hu₂ := srvBootRow_unbundle γ cnt fs ps ctxs id₂ _ $$ Hm₂
  ihave Hu₃ := srvBootRow_unbundle γ cnt fs ps ctxs id₃ _ $$ Hm₃
  icases Hwns' with ⟨Hw₁, Hw₂, Hw₃, -⟩
  imod (memberBoot_of γ ps ctxs reg₁ issued cnt wn fs gen γk Φs id₁ γm idx₁ cok₁ rev₁
      (xs (idPfxOf (W16 (uint.Z id₁)))) Hx₁ hiss hwn hfs hgen hc0 hch hlog hau
      hvs lm hrun hklg (hmem id₁ (by simp)) hpo HΦ₁ HnoSnap _ (kvLtOk_of_eq hlt)) $$ Hsrl Hcl H0 Hpm Hrc Hkv Hkvp Hu₁ Hw₁ Hreg₁ Hidx₁ Hcok₁ Hrev₁ Hpi₁ Hsr₁
    with ⟨%ρ₁, %Hρ₁, Hb₁⟩
  imod (memberBoot_of γ ps ctxs reg₂ issued cnt wn fs gen γk Φs id₂ γm idx₂ cok₂ rev₂
      (xs (idPfxOf (W16 (uint.Z id₂)))) Hx₂ hiss hwn hfs hgen hc0 hch hlog hau
      hvs lm hrun hklg (hmem id₂ (by simp)) hpo HΦ₂ HnoSnap _ (kvLtOk_of_eq hlt)) $$ Hsrl Hcl H0 Hpm Hrc Hkv Hkvp Hu₂ Hw₂ Hreg₂ Hidx₂ Hcok₂ Hrev₂ Hpi₂ Hsr₂
    with ⟨%ρ₂, %Hρ₂, Hb₂⟩
  imod (memberBoot_of γ ps ctxs reg₃ issued cnt wn fs gen γk Φs id₃ γm idx₃ cok₃ rev₃
      (xs (idPfxOf (W16 (uint.Z id₃)))) Hx₃ hiss hwn hfs hgen hc0 hch hlog hau
      hvs lm hrun hklg (hmem id₃ (by simp)) hpo HΦ₃ HnoSnap _ (kvLtOk_of_eq hlt)) $$ Hsrl Hcl H0 Hpm Hrc Hkv Hkvp Hu₃ Hw₃ Hreg₃ Hidx₃ Hcok₃ Hrev₃ Hpi₃ Hsr₃
    with ⟨%ρ₃, %Hρ₃, Hb₃⟩
  -- the raft network (rafthttp stage 6d; until then a slot per member): each peer address
  -- reserved for the raft protocol, so every member's transport may post to the others'
  imod (netNames_alloc (srvNet γ) dir (∅ : GMap w64 Unit) ⊤) with ⟨%γn, %Hγn, -, #Hreg, #Hrnw0⟩
  ihave #Hrnw := leasehttp.renewRegInv_of_inv γn.rnw $$ Hrnw0
  have Hd0' : γn.dir 0 = [] := by rw [Hγn.2]; exact Hd0
  imod (netHttp_reserve3P γn a₁ a₂ a₃ Hd0' (fun i h hm => Hhost i h (by rw [← Hγn.2]; exact hm)))
    $$ Hreg Hrnw Hf₁ Hf₂ Hf₃ with ⟨#Hnet, #Hpao, ⟨Hq₁, Ho₁⟩, ⟨Hq₂, Ho₂⟩, ⟨Hq₃, Ho₃⟩⟩
  ihave #Hs₁ := Hnet $$ %id₁
  ihave #Hs₂ := Hnet $$ %id₂
  ihave #Hs₃ := Hnet $$ %id₃
  obtain ⟨hst₁, hc0₁, hch₁, hlog₁, hs₁, hkg₁⟩ := Hρ₁
  obtain ⟨hst₂, hc0₂, hch₂, hlog₂, hs₂, hkg₂⟩ := Hρ₂
  obtain ⟨hst₃, hc0₃, hch₃, hlog₃, hs₃, hkg₃⟩ := Hρ₃
  imodintro
  iexists γ, reg₁, reg₂, reg₃, ρ₁, ρ₂, ρ₃,
    env₀ γm idx₁ rev₁ (srvApi.kvNx ρ₁.rd), env₀ γm idx₂ rev₂ (srvApi.kvNx ρ₂.rd),
    env₀ γm idx₃ rev₃ (srvApi.kvNx ρ₃.rd), Φs, γn
  iframe Hb₁ Hb₂ Hb₃ Hs₁ Hs₂ Hs₃ Hq₁ Ho₁ Hq₂ Ho₂ Hq₃ Ho₃ Hpao
  isplitr
  · simp only [ReqNames.kv]
    rw [kvWlIs_congr hkg₁.wlg, kvWlIs_congr hkg₂.wlg, kvWlIs_congr hkg₃.wlg]
    isplitr; · iexact Hpin
    isplitr; · iexact Hpin
    iexact Hpin
  isplitr
  · ipureintro
    refine ⟨hvs, hrule, hboot, Hγn.1, Hγn.2, by rw [hlog₁, hlog],
      by rw [hst₂, hst₁], by rw [hst₃, hst₁],
      by funext B; unfold kvModel kvFold; rw [hc0₂, hch₂, hlog₂, hc0₁, hch₁, hlog₁],
      by funext B; unfold kvModel kvFold; rw [hc0₃, hch₃, hlog₃, hc0₁, hch₁, hlog₁],
      by rw [hlog₂, hlog], by rw [hlog₃, hlog],
      kvSame_trans hs₂ (kvSame_symm hs₁), kvSame_trans hs₃ (kvSame_symm hs₁),
      by rw [hs₁.2.2.2.2.2, hkr],
      by rw [hkg₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcapk]; try rfl,
      by rw [hkg₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcapk]; try rfl,
      by rw [hkg₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcapk]; try rfl⟩
  rw [← hboot]
  rw [etcdKV_congr ρ₁.rd.kv γk hst₁,
    show kvModelSt ρ₁.rd.kv (bootEntries γ.boot) = kvModelSt γk (bootEntries γ.boot) by
      unfold kvModelSt kvLeases kvModel kvFold; rw [hc0₁, hch₁, hlog₁]]
  iexact Hetcd

/-- **What `Main` takes of the ghost state, for its cluster** (see the file header; hub step 7's
R, 2026-11-05): `alloc3Http` on the members' start bundles (`memberStartRes`, each with its peer
address `aᵢ` and its optional client address `cᵢ`), the peers' unregistered protocols reserved for
the network's raft protocol: each member's start bundle becomes its fresh bundle at the network
`γn` (`memberFreshRes`), what its first-start starter takes. -/
theorem alloc3W (hne : mvcc.api.names_nonempty.law) (id₁ id₂ id₃ : w64) (ps : List w64) (hperm : ps.Perm [id₁, id₂, id₃])
    (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString)
    (a₁ a₂ a₃ : GoString) (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h = a₁ ∨ h = a₂ ∨ h = a₃)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (n₁ n₂ n₃ : GoString) (c₁ c₂ c₃ : Option GoString)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart [id₁, id₂, id₃])
    (cret : Nat := 0)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      memberStartRes (GF := GF) n₁ ⟨some a₁, c₁⟩ -∗ memberStartRes (GF := GF) n₂ ⟨some a₂, c₂⟩ -∗
      memberStartRes (GF := GF) n₃ ⟨some a₃, c₃⟩ ={⊤}=∗
      ∃ (γ : SrvRaft) (reg₁ reg₂ reg₃ : GName) (ρ₁ ρ₂ ρ₃ : ReqNames)
        (E₁ E₂ E₃ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF),
      -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction, at each member's names
      (kvWlIs ρ₁.kv none ∗ kvWlIs ρ₂.kv none ∗ kvWlIs ρ₃.kv none) ∗
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ₁.rd.kv.log0 = [[], []] ∧
        ρ₂.rd.kv.st = ρ₁.rd.kv.st ∧ ρ₃.rd.kv.st = ρ₁.rd.kv.st ∧
        kvModel ρ₂.rd.kv = kvModel ρ₁.rd.kv ∧ kvModel ρ₃.rd.kv = kvModel ρ₁.rd.kv ∧
        ρ₂.rd.kv.log0 = [[], []] ∧ ρ₃.rd.kv.log0 = [[], []] ∧
        kvSame ρ₂.rd.kv ρ₁.rd.kv ∧ kvSame ρ₃.rd.kv ρ₁.rd.kv ∧
        ρ₁.rd.kv.cret = cret ∧
        -- (#90 P3b packet B) the members do not cap their TTLs
        ρ₁.rd.kv.lt.cap = false ∧ ρ₂.rd.kv.lt.cap = false ∧ ρ₃.rd.kv.lt.cap = false⌝ ∗
      memberBoot { γ with reg := reg₁ } ctxs ρ₁ E₁ Φs id₁ lm ∗
      (netHttpOk γn id₁ ∗ memberFreshRes n₁ ⟨some a₁, c₁⟩ γn) ∗
      memberBoot { γ with reg := reg₂ } ctxs ρ₂ E₂ Φs id₂ lm ∗
      (netHttpOk γn id₂ ∗ memberFreshRes n₂ ⟨some a₂, c₂⟩ γn) ∗
      memberBoot { γ with reg := reg₃ } ctxs ρ₃ E₃ Φs id₃ lm ∗
      (netHttpOk γn id₃ ∗ memberFreshRes n₃ ⟨some a₃, c₃⟩ γn) ∗
      etcdKV ρ₁.rd.kv (kvModelSt ρ₁.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  simp only [memberStartRes, memberFreshRes]
  iintro #Htie #Hmarsh ⟨#Hv₁, WaHw₁, Hf₁, Hc₁⟩ ⟨#Hv₂, WaHw₂, Hf₂, Hc₂⟩ ⟨#Hv₃, WaHw₃, Hf₃, Hc₃⟩
  imod (alloc3Http hne id₁ id₂ id₃ ps hperm ctxs boot Hbc dir a₁ a₂ a₃ Hd0 Hhost Hrb
      Hrb2 lm hrun hap cret clk) $$ Htie Hmarsh Hf₁ Hf₂ Hf₃
    with ⟨%γ, %reg₁, %reg₂, %reg₃, %ρ₁, %ρ₂, %ρ₃, %E₁, %E₂, %E₃, %Φs, %γn, ⟨#Hp₁, #Hp₂, #Hp₃⟩, %Hγ, #Hpao, Hb₁, ⟨Hn₁, Ha₁, Ho₁⟩,
      Hb₂, ⟨Hn₂, Ha₂, Ho₂⟩, Hb₃, ⟨Hn₃, Ha₃, Ho₃⟩, Hetcd⟩
  imodintro
  iexists γ, reg₁, reg₂, reg₃, ρ₁, ρ₂, ρ₃, E₁, E₂, E₃, Φs, γn
  iframe; iframe #
  ipureintro; exact Hγ

/-- `alloc3W` without the workload pins. -/
theorem alloc3 (hne : mvcc.api.names_nonempty.law) (id₁ id₂ id₃ : w64) (ps : List w64) (hperm : ps.Perm [id₁, id₂, id₃])
    (ctxs : List (List w8)) (boot : List LogEntry)
    (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString)
    (a₁ a₂ a₃ : GoString) (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h = a₁ ∨ h = a₂ ∨ h = a₃)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (n₁ n₂ n₃ : GoString) (c₁ c₂ c₃ : Option GoString)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart [id₁, id₂, id₃])
    (cret : Nat := 0)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      memberStartRes (GF := GF) n₁ ⟨some a₁, c₁⟩ -∗ memberStartRes (GF := GF) n₂ ⟨some a₂, c₂⟩ -∗
      memberStartRes (GF := GF) n₃ ⟨some a₃, c₃⟩ ={⊤}=∗
      ∃ (γ : SrvRaft) (reg₁ reg₂ reg₃ : GName) (ρ₁ ρ₂ ρ₃ : ReqNames)
        (E₁ E₂ E₃ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF),
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧ γ.boot = LogEntry.toEntries boot 0 ∧
        γn.N = srvNet γ ∧ γn.dir = dir ∧ ρ₁.rd.kv.log0 = [[], []] ∧
        ρ₂.rd.kv.st = ρ₁.rd.kv.st ∧ ρ₃.rd.kv.st = ρ₁.rd.kv.st ∧
        kvModel ρ₂.rd.kv = kvModel ρ₁.rd.kv ∧ kvModel ρ₃.rd.kv = kvModel ρ₁.rd.kv ∧
        ρ₂.rd.kv.log0 = [[], []] ∧ ρ₃.rd.kv.log0 = [[], []] ∧
        kvSame ρ₂.rd.kv ρ₁.rd.kv ∧ kvSame ρ₃.rd.kv ρ₁.rd.kv ∧
        ρ₁.rd.kv.cret = cret ∧
        -- (#90 P3b packet B) the members do not cap their TTLs
        ρ₁.rd.kv.lt.cap = false ∧ ρ₂.rd.kv.lt.cap = false ∧ ρ₃.rd.kv.lt.cap = false⌝ ∗
      memberBoot { γ with reg := reg₁ } ctxs ρ₁ E₁ Φs id₁ lm ∗
      (netHttpOk γn id₁ ∗ memberFreshRes n₁ ⟨some a₁, c₁⟩ γn) ∗
      memberBoot { γ with reg := reg₂ } ctxs ρ₂ E₂ Φs id₂ lm ∗
      (netHttpOk γn id₂ ∗ memberFreshRes n₂ ⟨some a₂, c₂⟩ γn) ∗
      memberBoot { γ with reg := reg₃ } ctxs ρ₃ E₃ Φs id₃ lm ∗
      (netHttpOk γn id₃ ∗ memberFreshRes n₃ ⟨some a₃, c₃⟩ γn) ∗
      etcdKV ρ₁.rd.kv (kvModelSt ρ₁.rd.kv (bootEntries (LogEntry.toEntries boot 0))) := by
  iintro #Htie #Hmarsh H₁ H₂ H₃
  imod (alloc3W hne id₁ id₂ id₃ ps hperm ctxs boot Hbc dir a₁ a₂ a₃ Hd0 Hhost Hrb Hrb2 n₁ n₂ n₃ c₁ c₂ c₃
      lm hrun hap cret clk) $$ Htie Hmarsh H₁ H₂ H₃
    with ⟨%γ, %reg₁, %reg₂, %reg₃, %ρ₁, %ρ₂, %ρ₃, %E₁, %E₂, %E₃, %Φs, %γn, -, H⟩
  imodintro
  iexists γ, reg₁, reg₂, reg₃, ρ₁, ρ₂, ρ₃, E₁, E₂, E₃, Φs, γn
  iexact H

end alloc

end etcdstart
end EtcdGrove
end Perennial
