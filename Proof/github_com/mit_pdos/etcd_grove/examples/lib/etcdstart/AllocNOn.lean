/-
**The cluster's ghost state with auth on, for a cluster of any size** (authN, 2026-11-15): `allocN`
(`AllocN.lean`) with the mode-`on` allocators (`alloc3On`'s: `srvClusterBootOn_alloc`,
`memberBootOn_of`), and every member's names of one cluster (`sameCluster` with the head member's).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3On
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersAuthDefs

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

/-- A member's names at the cluster's, with auth on (`memberGOk`'s, and the auth history's and the
raft names' fields, what `sameCluster` reads). -/
def memberGOkOn (γ : SrvRaft) (γk : KVNames) (g : MemberG GF) : Prop :=
  ∃ r, g.γ = { γ with reg := r } ∧ g.ρ.rd.raft = ⟨{ γ with reg := r }, [], W64 0⟩ ∧
    g.ρ.rd.kv.st = γk.st ∧ g.ρ.rd.kv.c0 = γk.c0 ∧ g.ρ.rd.kv.ch0 = γk.ch0 ∧
    g.ρ.rd.kv.log0 = γk.log0 ∧ g.ρ.rd.kv.hist = γk.hist ∧ kvCongr g.ρ.rd.kv γk

theorem sameCluster_of_gOkOn (γ : SrvRaft) (γk : KVNames) (g g' : MemberG GF)
    (h : memberGOkOn γ γk g) (h' : memberGOkOn γ γk g') : sameCluster g.ρ g'.ρ := by
  obtain ⟨r, -, hr, h1, h2, h3, h4, h5, -⟩ := h
  obtain ⟨r', -, hr', h1', h2', h3', h4', h5', -⟩ := h'
  refine ⟨by rw [h1, h1'], by rw [h2, h2'], by rw [h3, h3'], by rw [h4, h4'], by rw [h5, h5'],
    ?_, ?_, ?_, ?_⟩ <;> rw [hr, hr']

/-- **Every member's `memberBootOn`, from the cluster's allocation with auth on**: `memberBoots_of`
with `memberBootOn_ofMC`, at the lease mode `lm` (auth-lease S4, 2026-11-16). -/
theorem memberBootsOn_ofM (γ : SrvRaft) (ps : List w64) (ctxs : List (List w8))
    (issued cnt wn fs gen : GName) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (γm : mvcc.api.MvccName) (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName)
    (xs : w64 → GName)
    (Hiss : γk.ids.issued = issued) (Hwn : γk.ids.wn = wn) (Hfs : γk.ids.fs = fs)
    (Hgen : γk.ids.gen = gen)
    (Hc0 : γk.c0 = W64 0)
    (Hch : γk.ch0 = apply.alarmChain true false false) (Hlog : γk.log0 = [[], []])
    (Hvs : γ.vs = ps)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (Hklm : γk.lm = lm) (hpo : kvPfxOk γk)
    (Hau : γk.au = true)
    -- (#90 pg3) the cluster's lease timing constants `lt`'s
    (lt : LeaseTimeNames) (Hlt : kvLtOk γk lt)
    (L : List w64) (hpfx : ∀ id ∈ L, lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps)
    (HΦ : ∀ id ∈ L, Φs (idPfxOf (W16 (uint.Z id))) = srvFloorFacts (GF := GF) (idx id).slog)
    (Hx : ∀ id ∈ L, xs (idPfxOf (W16 (uint.Z id))) = (idx id).slog) :
    ⊢ srvRaftLogInv (⟨γ, [], W64 0⟩ : ServerRaftNames) -∗
      idClusterInv issued cnt wn fs gen srvFloorFacts -∗ (W64 0) ↪[issued]□ (none : Option IdClaimV) -∗
      srvPropMint ⟨γ, [], W64 0⟩ γk.ids -∗ srvRdCtxInv ⟨γ, [], W64 0⟩ issued -∗
      kvInv ⟨γ, [], W64 0⟩ γk -∗
      ([∗list] id ∈ L, ((idPfxOf (W16 (uint.Z id)), 0) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
          idKeyFactAt fs (idPfxOf (W16 (uint.Z id)), 0) (xs (idPfxOf (W16 (uint.Z id)))) ∗
          (nodeBoot γ.cl srvClusterN ps ctxs id ∗ raftState γ.cl id RaftState.init ∗
            nodeVacant γ.cl id) ∗
          ∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit))) -∗
      ([∗list] id ∈ L, idWaitTokAt wn (idPfxOf (W16 (uint.Z id)), 0)) -∗
      ([∗list] id ∈ L, srvApi.newServerStoreFreshA (GF := GF) (idx id) ∗
        ghostMapAuth (cok id) 1 (∅ : GMap w64 mvcc.Log) ∗
        ghostMapAuth (rev id) 1 (∅ : GMap w64 Unit) ∗
        ghostMapAuth (reg id) 1 (∅ : GMap Loc MemStorNamesRec)) -∗
      ([∗list] id ∈ L, idPfxInv gen (idPfxOf (W16 (uint.Z id)))) -∗
      -- (#90 pg13, S6-b (1)) each member's registration right as the claims' spender
      ([∗list] id ∈ L, spRight γk id) ==∗
      ∃ gs : List (MemberG GF), ⌜gs.map (·.id) = L ∧ ∀ g ∈ gs, memberGOkOn γ γk g⌝ ∗
        [∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id lm lt := by
  induction L with
  | nil =>
    iintro #_ #_ #_ #_ #_ #_ _ _ _ _ _
    imodintro
    iexists []
    isplitr
    · ipureintro; exact ⟨rfl, fun g h => by simp at h⟩
    iempintro
  | cons q L ih =>
    iintro #Hsrl #Hcl #H0 #Hpm #Hrc #Hkv Hms Hws Hns Hpis Hsps
    ihave Hsps := BigSepL.bigSepL_cons.1 $$ Hsps
    icases Hsps with ⟨Hsp, Hsps⟩
    ihave Hsp := spWand_intro q (lm = .revocable) $$ Hsp
    ihave Hpis := BigSepL.bigSepL_cons.1 $$ Hpis
    icases Hpis with ⟨#Hpi, Hpis⟩
    ihave Hms := BigSepL.bigSepL_cons.1 $$ Hms
    ihave Hws := BigSepL.bigSepL_cons.1 $$ Hws
    ihave Hns := BigSepL.bigSepL_cons.1 $$ Hns
    icases Hms with ⟨Hm, Hms⟩
    icases Hws with ⟨Hw, Hws⟩
    icases Hns with ⟨⟨Hi, Hc, Hr, Hg⟩, Hns⟩
    imod (memberBootOn_ofMC γ ps ctxs (reg q) issued cnt wn fs gen γk Φs q γm (idx q) (cok q) (rev q)
        (xs (idPfxOf (W16 (uint.Z q)))) (Hx q (by simp)) Hiss Hwn Hfs Hgen Hc0 Hch Hlog Hvs
        lm hrun Hklm (hpfx q (by simp)) hpo (HΦ q (by simp)) Hau lt Hlt)
      $$ Hsrl Hcl H0 Hpm Hrc Hkv Hm Hw Hg Hi Hc Hr Hpi Hsp with ⟨%ρ, %Hρ, Hb⟩
    imod (ih (fun id h => hpfx id (List.mem_cons_of_mem _ h))
        (fun id h => HΦ id (List.mem_cons_of_mem _ h))
        (fun id h => Hx id (List.mem_cons_of_mem _ h)))
      $$ Hsrl Hcl H0 Hpm Hrc Hkv Hms Hws Hns Hpis Hsps with ⟨%gs, %Hgs, Hbs⟩
    imodintro
    iexists ⟨q, { γ with reg := reg q }, ρ, env₀ γm (idx q) (rev q) (srvApi.kvNx ρ.rd)⟩ :: gs
    isplitr
    · ipureintro
      refine ⟨by simp [Hgs.1], fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · obtain ⟨h1, h2, h3, h4, h5, h6, -, hcg⟩ := Hρ
        exact ⟨reg q, rfl, h6, h1, h2, h3, h4, h5, hcg⟩
      · exact Hgs.2 g hg
    iapply BigSepL.bigSepL_cons.2
    iframe

/-- **What `Main` takes of the ghost state with auth on, for a cluster of any size**: `allocN`'s with
the mode-`on` allocators (`alloc3On`'s), for the members `ms` whose ids are `ids` in the members'
order, `id0` one of them: every member's `memberBootOn` at names of one cluster (`memberGOkOn`), the
head KV names' store at the boot state and the auth history's view; (auth-lease S4, 2026-11-16) at the
lease mode `lm`, in the revocable mode with the members' ids apart (`leaseIdsApart`). -/
theorem allocNOnM (hne : mvcc.api.names_nonempty.law) (ids ps : List w64) (hperm : ps.Perm ids)
    (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString) (ms : List (GoString × GoString × Option GoString))
    (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h ∈ ms.map (·.2.1))
    -- a member per id: at least one, whose start bundle says that the start is over (for `netHttpOk`)
    (hlen : ms.length = ids.length)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hrun : lease.runCfg (GF := GF) lm lm)
    (hap : lm = .revocable → leaseIdsApart ids)
    -- (auth-lease S4, D-k) raft's no-snapshot mode, the caller's choice (`srvClusterBootOn_alloc`'s)
    (ns : Bool := false)
    -- (#90 pg25, S7a) the KV names' clock name, the caller's (its guarded mirror the premise)
    (clk : GName := 0) :
    ⊢ (⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      ([∗list] m ∈ ms, memberStartRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩) ={⊤}=∗
      ∃ (γ : SrvRaft) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF) (gs : List (MemberG GF)),
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧ γn.N = srvNet γ ∧ γn.dir = dir ∧
        gs.map (·.id) = ids ∧ (∀ g ∈ gs, memberGOkOn γ γk g) ∧
        γk.c0 = W64 0 ∧ γk.log0 = [[], []]⌝ ∗
      -- (auth-lease S4, D-k) the members' cluster in raft's no-snapshot mode exactly when `ns`
      ⌜clusterNoSnap γ.cl ↔ ns = true⌝ ∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
      ([∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id lm) ∗
      ([∗list] m ∈ ms, memberFreshRes m.1 ⟨some m.2.1, m.2.2⟩ γn) ∗
      etcdKV γk (kvStateOf (kvModel γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
      authHistView γk [srvAuthSt0] := by
  obtain ⟨Hpnd, -, -⟩ := idPfxsOf_ok ps Hbc.lowNodup Hbc.lowNz
  have Hpsnd : ps.Nodup := by
    unfold idPfxsOf at Hpnd
    exact List.Pairwise.of_map _ (fun a b h e => h (by rw [e])) Hpnd
  have Hidnd : ids.Nodup := hperm.nodup_iff.1 Hpsnd
  have Hipnd : (idPfxsOf ids).Nodup := (hperm.map _).nodup_iff.1 Hpnd
  have Hpsne : ps ≠ [] := fun h => by rw [h] at hperm; exact absurd (hperm.symm.subset hid0) (by simp)
  have Hnz : W64 0 ∉ ps := fun h => Hbc.lowNz _ h (by decide)
  iintro #Htie #Hmarsh Hss
  -- the start is over: some member's bundle says it
  have hms : ms ≠ [] := fun h => by
    rw [h] at hlen; exact absurd hid0 (by rw [List.length_eq_zero_iff.1 hlen.symm]; simp)
  ihave Hss := memberStartRes_overs ms hms $$ Hss
  icases Hss with ⟨#Hover, Hss⟩
  ihave Hss := BigSepL.bigSepL_mono (fun {k m} _ => memberStartRes_split (GF := GF) m.1 m.2.1 m.2.2) $$ Hss
  ihave Hss := BigSepL.bigSepL_sep_eqv.1 $$ Hss
  icases Hss with ⟨Hfs, Hws⟩
  imod (newServerNames_allocL (GF := GF) ids Hidnd) with ⟨%idx, %cok, %rev, %reg, Hns⟩
  have γm : mvcc.api.MvccName := Classical.choice hne.1
  imod (srvClusterBootOn_alloc (GF := GF) ps ctxs boot (xsOf ids idx) (reg id0) Hrb Hrb2 Hbc Hpsnd
      Hpsne Hnz lm (idPfxOf (W16 (uint.Z id0))) (idPfxsOf ids)
      (gpsOk_of_apart lm ids id0 hid0 hap) ns (au := true) (hwlau := fun _ => rfl) (clk := clk)) $$ Htie Hmarsh
    with ⟨%γ, %issued, %cnt, %wn, %fs, %gen, %γk, %Hγ, %Hns, #Hsrl, #Hkv, -, Hetcd, Hview, #Hcl, #H0, #Hpm,
      #Hrc, Hms, Hwns, Hpis, Hspr⟩
  obtain ⟨hvs, hrule, hboot, -, hc0, hch, hlog, hiss, -, hwn, hfs, hgen, hklm, hgp, hgps, -, hau, hlt⟩ := Hγ
  ihave Hspr := (BigSepL.bigSepL_perm hperm).1 $$ Hspr
  -- (no-mode N3 m5a) an auth-on deployment (`au := true`): the client's half of the KV state is returned
  isimp only [hau, Bool.true_eq_false, _root_.and_false, ↓reduceIte] at Hetcd
  ihave Hpis := (BigSepL.bigSepL_perm hperm).1 $$ Hpis
  have hpo : kvPfxOk γk := kvPfxOk_of_apart γk ids id0 hid0 hgp hgps (fun h => hap (hklm ▸ h))
  ihave Hms := (BigSepL.bigSepL_perm hperm).1 $$ Hms
  ihave Hwns := (BigSepL.bigSepL_perm hperm).1 $$ Hwns
  imod (memberBootsOn_ofM γ ps ctxs issued cnt wn fs gen γk (ΦsOf ids idx) γm idx cok rev reg (xsOf ids idx)
      hiss hwn hfs hgen hc0 hch hlog hvs lm hrun hklm hpo hau _ (kvLtOk_of_eq hlt) ids
      (fun id hid _ => by rw [hgps]; exact idPfxOf_mem_idPfxsOf _ id hid)
      (fun id hid => ΦsOf_at ids idx Hipnd id hid) (fun id hid => xsOf_at ids idx Hipnd id hid))
    $$ Hsrl Hcl H0 Hpm Hrc Hkv Hms Hwns Hns Hpis Hspr with ⟨%gs, %Hgs, Hbs⟩
  imod (netNames_alloc (srvNet γ) dir (∅ : GMap w64 Unit) ⊤) with ⟨%γn, %Hγn, -, #Hreg⟩
  have Hlans : γn.N.lans := by rw [Hγn.1]; exact Hns.2
  have Hd0' : γn.dir 0 = [] := by rw [Hγn.2]; exact Hd0
  ihave Hfs : [∗list] a ∈ ms.map (·.2.1), netAddrFree (GF := GF) a ∗ http.proxyOk (GF := GF) a $$ [Hfs]
  · rw [BigSepL.bigSepL_map]; iexact Hfs
  imod (netHttp_reserveLP γn (ms.map (·.2.1)) Hd0' (fun i h hm => Hhost i h (by rw [← Hγn.2]; exact hm)))
    $$ Hover Hreg Hfs with ⟨#Hnet, #Hpao, Hos⟩
  rw [BigSepL.bigSepL_map] at *
  ihave Hfr := BigSepL.bigSepL_wand $$ Hos [Hws]
  · iapply BigSepL.bigSepL_mono (fun {k m} _ => forall_elim γn) $$ Hws
  -- (lease 7(b) Phase B) each fresh bundle with the network's peer URLs' protocol
  ihave Hfr : [∗list] m ∈ ms, memberFreshRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩ γn $$ [Hfr]
  · iapply BigSepL.bigSepL_impl $$ Hfr
    iintro !> %k %x %_ Hw
    iapply Hw $$ Hpao %Hlans
  imodintro
  iexists γ, γk, ΦsOf ids idx, γn, gs
  rw [← hboot]
  iframe Hbs Hfr Hetcd Hview
  isplitr
  · ipureintro
    exact ⟨hvs, by rw [hboot]; exact hrule, rfl, Hγn.1, Hγn.2, Hgs.1, Hgs.2, hc0, hlog⟩
  isplitr
  · ipureintro; exact Hns.1
  iexact Hnet



/-- **What `Main` takes of the ghost state with auth on, for a cluster of any size**, at the lease mode
`none` (`allocNOnM`'s). -/
theorem allocNOn (hne : mvcc.api.names_nonempty.law) (ids ps : List w64) (hperm : ps.Perm ids)
    (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (dir : w64 → List GoString) (ms : List (GoString × GoString × Option GoString))
    (Hd0 : dir 0 = [])
    (Hhost : ∀ (i : w64) (h : GoString), go!"http://" ++ h ∈ dir i → h ∈ ms.map (·.2.1))
    -- a member per id: at least one, whose start bundle says that the start is over (for `netHttpOk`)
    (hlen : ms.length = ids.length)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61) :
    ⊢ bootMarshal (GF := GF) ps ctxs (LogEntry.toEntries boot 0) -∗
      ([∗list] m ∈ ms, memberStartRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩) ={⊤}=∗
      ∃ (γ : SrvRaft) (γk : KVNames) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γn : NetNames GF) (gs : List (MemberG GF)),
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧ γn.N = srvNet γ ∧ γn.dir = dir ∧
        gs.map (·.id) = ids ∧ (∀ g ∈ gs, memberGOkOn γ γk g) ∧
        γk.c0 = W64 0 ∧ γk.log0 = [[], []]⌝ ∗
      (□ ∀ lid : w64, netHttpOk γn lid) ∗
      ([∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id) ∗
      ([∗list] m ∈ ms, memberFreshRes m.1 ⟨some m.2.1, m.2.2⟩ γn) ∗
      etcdKV γk (kvStateOf (kvModel γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
      authHistView γk [srvAuthSt0] := by
  iintro #Hm Hs
  -- (#90 pg26, S7a) the lease mode `none`: no clock mirror to give
  ihave #Htie := leasetiming.clockTieXc_nonRev (GF := GF) .none (fun h => nomatch h) 0
  imod (allocNOnM hne ids ps hperm id0 hid0 ctxs boot Hbc dir ms Hd0 Hhost hlen Hrb Hrb2 .none
      lease.runCfg_none (fun h => nomatch h)) $$ Htie Hm Hs
    with ⟨%γ, %γk, %Φs, %γn, %gs, Hp, -, Hr⟩
  imodintro
  iexists γ, γk, Φs, γn, gs
  isplitl [Hp]
  · iexact Hp
  iexact Hr


/-- **Each member with its ghost names and its premises, with auth on, at the lease mode `m`**
(`StartMembersAuth`'s precondition; putgetN's `memberPres_of` at `bootPremiseOn` and `memberBootOn`;
authN's `Main`, moved here and generalized over `m` for authlease's, auth-lease S4). -/
theorem memberPresOn_of (N : Nat) (tok : GoString) (ms0 : List GMember) (ps : List w64)
    (bootLog : List EntryM) (ctxs : List (List w8)) (dir : w64 → List GoString)
    (Φs : w64 → w64 → List w8 → GName → IProp GF) (γn : NetNames GF)
    (ms : List GMember) (gs : List (MemberG GF)) (ids : List w64)
    (hids : gs.map (·.id) = ids) (hlen : ms.length = gs.length) (m : lease.Mode := .none) :
    ⊢ ([∗list] m; id ∈ ms; ids,
        bootPremiseOn N ps bootLog ctxs dir tok m.Name' (urlsN ms0 m) id) -∗
      (□ ∀ lid : w64, netHttpOk γn lid) -∗
      ([∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id m) -∗
      (□ ∀ g : MemberG GF, ⌜g ∈ gs⌝ -∗ authExpiryCap true g.ρ.kv) -∗
      ([∗list] m ∈ ms, memberFreshRes m.Name' ⟨some m.Peer', none⟩ γn) -∗
      [∗list] x ∈ ms.zip gs, memberPreOn N tok ms0 ps bootLog ctxs dir Φs γn x m := by
  induction ms generalizing gs ids with
  | nil =>
    iintro _ _ _ _ _
    simp only [List.zip_nil_left]
    iempintro
  | cons m' ms ih =>
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      subst hids
      simp only [List.map_cons]
      iintro Hbp #Hnet Hb #Hex Hf
      ihave Hbp := BigSepL2.bigSepL2_cons.1 $$ Hbp
      ihave Hb := BigSepL.bigSepL_cons.1 $$ Hb
      ihave Hf := BigSepL.bigSepL_cons.1 $$ Hf
      icases Hbp with ⟨Hbp1, Hbp⟩
      icases Hb with ⟨Hb1, Hb⟩
      icases Hf with ⟨Hf1, Hf⟩
      rw [List.zip_cons_cons]
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hbp1 Hb1 Hf1]
      · iunfold memberPreOn
        ihave #Hcap := Hex $$ %g %(by simp)
        iframe Hcap
        iframe
        iapply Hnet
      iapply (ih gs (gs.map (·.id)) rfl (by simpa using hlen)) $$ Hbp Hnet Hb [] Hf
      iintro !> %g' %hg
      iapply Hex $$ %g' %(List.mem_cons_of_mem _ hg)

/-- **A member's KV names are at its boot bundle's lease mode, with auth on** (`memberBootOn`'s
`lease.runCfg`). -/
theorem memberBootsOn_lm (ctxs : List (List w8)) (Φs : w64 → w64 → List w8 → GName → IProp GF)
    (lm : lease.Mode) (gs : List (MemberG GF)) :
    ([∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id lm) ⊢
      ⌜∀ g ∈ gs, g.ρ.rd.kv.lm = lm⌝ ∗ [∗list] g ∈ gs, memberBootOn g.γ ctxs g.ρ g.E Φs g.id lm := by
  induction gs with
  | nil =>
    iintro H
    iframe
    ipureintro; intro g hg; simp at hg
  | cons g gs ih =>
    iintro H
    ihave H := BigSepL.bigSepL_cons.1 $$ H
    icases H with ⟨H1, H⟩
    ihave ⟨%Hr, H⟩ := ih $$ H
    iunfold memberBootOn at H1
    icases H1 with ⟨%Hp, H1⟩
    isplitr
    · ipureintro
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact lease.runCfg_lm Hp.2.2.2.2.2.2.2.1
      · exact Hr g' hg'
    iapply BigSepL.bigSepL_cons.2
    iframe H
    iunfold memberBootOn
    iframe H1
    ipureintro; exact Hp

/-- client's half of the KV state at the cluster's KV names is the one at a member's. -/
theorem etcdKV_member (γ : SrvRaft) (γk : KVNames) (g : MemberG GF) (h : memberGOkOn γ γk g)
    (σ : KVState) : etcdKV (GF := GF) γk σ ⊢ etcdKV g.ρ.rd.kv σ := by
  obtain ⟨-, -, -, h1, -⟩ := h
  unfold etcdKV
  rw [h1]

/-- The client's view of the auth history at the cluster's KV names is the one at a member's. -/
theorem authHistView_member (γ : SrvRaft) (γk : KVNames) (g : MemberG GF) (h : memberGOkOn γ γk g)
    (hs : List auth.AuthState) : authHistView (GF := GF) γk hs ⊢ authHistView g.ρ.rd.kv hs := by
  obtain ⟨-, -, -, -, -, -, -, h5, -⟩ := h
  unfold authHistView
  rw [h5]

end alloc

end etcdstart
end EtcdGrove
end Perennial
