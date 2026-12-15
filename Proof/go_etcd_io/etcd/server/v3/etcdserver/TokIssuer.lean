/- Record the committed entry before giving the provider the right to issue a token. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.auth.Tokens

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The provider uses the consistent index immediately preceding this entry. -/
def tokOrigin (r : ServerRaftNames) (t u : GoString) : IProp GF :=
  iprop(∃ (L : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
      (am : apply.AuthenticateModel) (x : w64), srvRLogLb r (L ++ [m]) ∗
      ⌜m.typ = W32 0 ∧ m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧
        rq.authenticate = some am ∧ uint.Z x + 1 = uint.Z m.index ∧ 1 ≤ uint.Z x ∧
        t = auth.simpleTok am.simpleToken x ∧ u = am.name⌝)

instance (r : ServerRaftNames) (t u : GoString) : Persistent (tokOrigin (GF := GF) r t u) := by
  unfold tokOrigin; infer_instance
instance (r : ServerRaftNames) (t u : GoString) : Timeless (tokOrigin (GF := GF) r t u) := by
  unfold tokOrigin; infer_instance

def tokIssuerN : Namespace := nroot .@ "tok_cmt"

def tokIssuerBody (r : ServerRaftNames) (g : GName) : IProp GF :=
  iprop(∃ F : GMap GoString GoString, ghostMapAuth g (1 : Qp).half F ∗
    □ ∀ (t u : GoString), ⌜F.lookup t = some u⌝ -∗ tokOrigin r t u)

def tokRegistry (r : ServerRaftNames) (g : GName) : IProp GF :=
  inv tokIssuerN (tokIssuerBody r g)

instance (r : ServerRaftNames) (g : GName) : Persistent (tokRegistry (GF := GF) r g) := by
  unfold tokRegistry; infer_instance

/-- Ordinary servers can retain the whole map. In a distributed server the
    invariant holds the second half so any RPC can read the origin. -/
def tokIssuer (r : ServerRaftNames) (g : GName) (n : Int) : IProp GF :=
  iprop(auth.freshBelow g n ∨ (tokRegistry r g ∗ ∃ F : GMap GoString GoString,
    ghostMapAuth g (1 : Qp).half F ∗
    ⌜∀ t, F.lookup t ≠ none → ∃ (pre : GoString) (i : w64), t = auth.simpleTok pre i ∧ uint.Z i < n⌝))

theorem tokIssuer_install (r : ServerRaftNames) (g : GName) (E : CoPset) :
    ghostMapAuth (GF := GF) g 1 (∅ : GMap GoString GoString) ⊢
      |={E}=> tokIssuer r g 0 ∗ tokRegistry r g := by
  iintro Ha
  icases (ghostMapAuth_halves (GF := GF) g (∅ : GMap GoString GoString)).1 $$ Ha with ⟨Ha, Hb⟩
  imod inv_alloc tokIssuerN E (tokIssuerBody r g) $$ [Ha] with #Hi
  · inext; iunfold tokIssuerBody; iexists ∅; iframe Ha
    iintro !> %t %u %h; simp at h
  imodintro
  isplitl [Hb]
  · iunfold tokIssuer; iright; isplitr
    · iunfold tokRegistry; iexact Hi
    iexists ∅; iframe Hb
    ipureintro; simp
  iunfold tokRegistry; iexact Hi

theorem tokRegistry_lookup (r : ServerRaftNames) (γa : auth.AuthNames) (t u : GoString)
    (E : CoPset) (hE : (↑tokIssuerN : CoPset) ⊆ E) :
    tokRegistry (GF := GF) r γa.tok ∗ auth.tokIssued γa t u ⊢ |={E}=> tokOrigin r t u := by
  unfold tokRegistry tokIssuerBody auth.tokIssued
  iintro ⟨#Hi, #Ht, -⟩
  iinv Hi with ⟨%F, >Ha, #Hrel⟩ Hcl
  icombine Ha Ht gives %hk
  imod Hcl $$ [Ha] with -
  · inext; iexists F; iframe Ha; iexact Hrel
  imod Hrel with #Hrel
  imodintro
  iapply Hrel $$ %t %u %hk

theorem tokIssuer_mint (r : ServerRaftNames) (g : GName) (n : Int) (x : w64)
    (pre user : GoString) (hx : n ≤ uint.Z x) :
    tokIssuer (GF := GF) r g n ∗ tokOrigin r (auth.simpleTok pre x) user ⊢
      |={⊤}=> tokIssuer r g (uint.Z x + 1) ∗ ghostMapElem g (auth.simpleTok pre x) (DFrac.own 1) user := by
  unfold tokIssuer tokRegistry tokIssuerBody
  iintro ⟨(Hf | ⟨#Hi, %F, Ha, %hf⟩), #Ho⟩
  · imod auth.freshBelow_mint g n x pre user hx $$ Hf with ⟨Hf, Ht⟩
    imodintro; iframe Ht; ileft; iexact Hf
  iinv Hi with ⟨%G, >Hb, #Hrel⟩ Hcl
  ihave %he := ghostMapAuth_agree _ _ _ _ _ $$ Ha Hb
  subst G
  ihave Hfull := (ghostMapAuth_halves (GF := GF) g F).2 $$ [Ha Hb]
  · iframe Ha Hb
  have hnone : F.lookup (auth.simpleTok pre x) = none := by
    apply Decidable.byContradiction
    intro h
    obtain ⟨p, i, heq, hi⟩ := hf _ h
    have := auth.simpleTok_idx_inj _ _ _ _ heq
    subst this; omega
  imod ghost_map_insert (auth.simpleTok pre x) user hnone $$ Hfull with ⟨Ha, Ht⟩
  icases (ghostMapAuth_halves (GF := GF) g (F.insert (auth.simpleTok pre x) user)).1 $$ Ha with ⟨Ha, Hb⟩
  imod Hcl $$ [Ha] with -
  · inext; iexists F.insert (auth.simpleTok pre x) user; iframe Ha
    iintro !> %t %u %hk
    by_cases h : t = auth.simpleTok pre x
    · subst t
      have hu : u = user := by simpa [GMap.insert] using hk.symm
      subst u; iexact Ho
    · iapply Hrel $$ %t %u
      ipureintro; simpa [GMap.insert, Ne.symm h] using hk
  imodintro; iframe Ht; iright; isplitr
  · iexact Hi
  iexists F.insert (auth.simpleTok pre x) user; iframe Hb
  ipureintro
  intro t ht
  by_cases h : t = auth.simpleTok pre x
  · exact ⟨pre, x, h, by omega⟩
  obtain ⟨p, i, heq, hi⟩ := hf t (by simpa [GMap.insert, Ne.symm h] using ht)
  exact ⟨p, i, heq, by omega⟩

end EtcdGrove
end Perennial
