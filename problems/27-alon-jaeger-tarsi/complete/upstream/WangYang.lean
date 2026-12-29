/- Adapted from @yhay81, Left to Solve, commit 15bebe1643f6bbf5b1bcf75efe63c018504393c8.
   Apache-2.0. See LICENSE and NOTICE. We removed the challenge import and the
   final OMA.solution wrapper. All mathematical declarations are unchanged. -/
import Mathlib
/-! Alon-Jaeger-Tarsi |F|>=4; Wang & Yang, hexagon:2612.08926v1 (orig Lean 4.33.1). Credit: @yhay81 -/
namespace AJT
noncomputable section
open scoped BigOperators
open MvPolynomial
open Finset renaming HasAntidiagonal->cX,add_sum_erase->g4,card_bij->hh,card_empty->kz,card_eq_zero->mK,card_erase_add_one->lX,card_erase_of_mem->cS,card_insert_of_notMem->dJ,card_le_univ->mL,card_map->dh,card_pos->eb,card_union_of_disjoint->lL,disjoint_left->iQ,erase_insert->dX,erase_insert_of_ne->hJ,exists_mem_eq_sup->l6,ext_iff->nu,filter_eq_self->ka,filter_insert->hU,filter_map->iY,filter_subset->mG,filter_true_of_mem->iz,induction_on->b3,insert_erase->eQ,le_sup->ed,mem_add->c9,mem_biUnion->fm,mem_erase->a2,mem_filter->ad,mem_insert->dC,mem_insert_of_mem->ew,mem_insert_self->cD,mem_map->bX,mem_of_mem_erase->dV,mem_preimage->cZ,mem_range->ea,mem_sdiff->kF,mem_sort->gI,mem_toList->kA,mem_union->dD,mem_univ->aB,mul_prod_erase->iJ,mul_sum->bt,nodup_toList->kj,nonempty_iff_ne_empty->hF,notMem_empty->hX,notMem_erase->ey,not_nonempty_iff_eq_empty->lH,pairwise_sort->gA,prod_comm->ni,prod_congr->dZ,prod_const->m5,prod_empty->m6,prod_eq_zero->g6,prod_insert->ep,prod_map->fI,prod_mul_distrib->iE,prod_ne_zero_iff->hL,prod_subset->ko,prod_union->m4,range->hp,single_le_sum->dA,sort_empty->ky,sort_nodup->kw,sort_perm_toList->iD,subset_univ->fE,sum_add_distrib->c6,sum_apply->aJ,sum_bij->cE,sum_comm->dM,sum_congr->aH,sum_const_zero->g2,sum_empty->f3,sum_eq_single->cw,sum_eq_zero->bo,sum_eq_zero_iff->j7,sum_filter->kx,sum_filter_add_sum_filter_not->fv,sum_insert->ce,sum_ite_eq'->mY,sum_le_univ_sum_of_nonneg->gV,sum_map->nt,sum_mul->fK,sum_neg_distrib->eE,sum_sub_distrib->hP,sum_subset->iX,sup_le->ee,univ->af
open Fin renaming addCases->nR,cases->dc,cases_succ->jg,cases_zero->jf,castAdd->fs,castAddEmb->kV,castAddEmb_apply->g5,castAdd_injective->m0,castSucc->aP,castSuccEmb->am,castSuccEmb_apply->dK,castSucc_castPred->mZ,castSucc_inj->b9,castSucc_injective->ck,castSucc_lt_last->gB,castSucc_mk->hm,castSucc_ne_last->aO,coe_cast->nS,elim0->fO,ext_iff->nZ,is_le->k9,last->o,lastCases->av,le_last->k6,natAdd->gf,natAddEmb->k0,natAddEmb_apply->g8,natAdd_injective->m7,prod_univ_castSucc->mM,prod_univ_succ->nm,snoc->bv,snoc_castSucc->d9,snoc_last->gM,succEmb->gc,succ_injective->iZ,succ_ne_zero->nw,sum_univ_castSucc->bO,val_castAdd->nI,val_natAdd->nL,val_zero->hq
open Submodule renaming add_mem->aE,coe_sum->g9,comap->m1,eq_bot_iff->ma,eq_of_le_of_finrank_eq->dy,eq_top_of_finrank_eq->jI,exists_isCompl->g1,finrank_eq_zero->lP,finrank_le->dz,finrank_lt_finrank_of_lt->fT,finrank_mono->d6,finrank_sup_add_finrank_inf_eq->df,map_comap_eq_of_surjective->iq,mem_bot->eG,mem_comap->e4,mem_inf->km,mem_map->b0,mem_span_singleton->hD,mem_sup_left->gv,mem_sup_right->iB,mem_top->mH,mul_induction_on->iw,neg_mem->bP,smul_mem->ay,span->cp,span_induction->dU,span_le->eR,span_mono->ke,sub_mem->bQ,subset_span->cl,sum_mem->bq,zero_mem->ap
open List renaming Perm->ei,append_assoc->kG,cons_append->kJ,eq_of_mem_replicate->dg,filter->nT,filter_append->kC,filter_congr->nn,filter_cons->br,filter_cons_of_neg->mv,filter_cons_of_pos->mu,filter_eq_nil_iff->iI,filter_replicate->mN,foldr->gR,foldr_cons->i8,getElem_append_left->mn,getElem_append_right->mb,getElem_cons_succ->mI,getElem_cons_zero->kb,getElem_ofFn->kH,get_eq_getElem->fk,length->gO,length_cons->ct,length_eq_zero_iff->ms,length_map->h6,length_ofFn->kK,length_replicate->kg,map_append->eH,map_congr_left->g7,map_cons->a9,map_id->jo,map_map->b1,map_nil->ic,map_replicate->fn,mem_append->di,mem_cons->c1,mem_cons_of_mem->kk,mem_cons_self->kB,mem_filter->co,mem_map->ba,mem_singleton->kD,nil_append->fq,ofFn->ff,orderedInsert->nj,perm_append_comm->kf,perm_cons_erase->kl,perm_ext_iff_of_nodup->jY,perm_middle->nv,prod_cons->ho,prod_nil->nM,replicate->aD,replicate_succ->hY,replicate_zero->kp,sum_cons->kY,sum_nil->k2,toFinset_card_of_nodup->lY
open Pi renaming add_apply->bj,mul_apply->n0,neg_apply->cz,one_apply->ez,single->Z,single_apply->dr,single_eq_of_ne->b8,single_eq_same->nx,smul_apply->bi,sub_apply->cM,zero_apply->aM
open Finsupp renaming add_apply->dq,cons_succ->m2,cons_zero->m3,equivFunOnFinite->ax,equivFunOnFinite_symm_apply_apply->hz,finset_sum_apply->lZ,mapDomain->hZ,mapDomain_of_notMem_range->lB,mem_support_iff->j2,notMem_support_iff->jS,prod->jj,prod_of_support_subset->hC,single->bn,single_apply->iL,single_eq_of_ne->cs,single_eq_same->fy,sum->fr,sum_add_index'->j3,sum_fintype->bp,tail_apply->kn,tsub_apply->f1,weight->e9,weight_apply->bf,weight_single->mo,zero_apply->mO
open Module renaming Basis->dF,finBasis->h5,finBasisOfFinrankEq->iy,finrank->U,finrank_fin_fun->a5,finrank_self->iS
open Nat renaming Prime->cH,add_comm->nV,add_le_add->h7,add_le_add_right->m8,add_sub_cancel->i0,add_sub_cancel_left->hO,cast_add_one->kQ,cast_ne_zero->i4,cast_prod->nQ,cast_sum->nU,choose->ii,eq_zero_of_le_zero->iK,factorial_ne_zero->iR,factorial_succ->no,le_add_right->ny,le_of_dvd->nP,lt_one_iff->nN,lt_succ_of_le->kI,mul_le_mul_left->nk,mul_sub_left_distrib->mw,pos_of_ne_zero->np,strong_induction_on->j8,sub_self->gN,sub_sub->k7,sub_zero->hr,zero_le->ch,zero_lt_one->nJ,zero_sub->nW
open Int renaming castRingHom->i9,cast_mul->jl,cast_natCast->nz,cast_pow->nX,cast_prod->k1
open LinearMap renaming coe_mk->mP,domRestrict_apply->iv,finrank_range_add_finrank_ker->eu,ker->cg,mem_ker->fo,mem_range->hV,proj->gL,range->e7,range_eq_top->gw
open LinearEquiv renaming coe_toLinearMap->hE,finrank_map_eq->cW,symm_apply_apply->gW
open Function renaming Injective->dp,Surjective->gC,comp_apply->mx,comp_def->cK,update->i3,update_of_ne->fY,update_self->mq
open MvPolynomial renaming algHom_ext->lM,coeff_map->lQ,degreeOf_le_iff->jL,finSuccEquiv->jQ,finSuccEquiv_apply->jH,induction_on->fU,induction_on'->lI,map->iU,map_C->l7,map_X->l8,monomial_le_degreeOf->lq,totalDegree->g0,totalDegree_C->lJ,totalDegree_mul->gm,totalDegree_pow->jM,totalDegree_sub->gl
open Ideal renaming add_mem->ga,map->n1,mul_mem_left->fF,mul_mem_mul->h0,one_eq_top->nq,pow_le_pow_right->my,span->jp,span_le->kW,subset_span->fp,sum_mem->kX,zero_mem->kR
open Polynomial renaming aeval->mJ,aeval_def->l9,degree_X_pow->lS,degree_eq_natDegree->lC,monic_X_sub_C->lR,monomial->kc
open Algebra renaming smul_def->bs
open Fintype renaming card->fL,card_fin->m9,equivFinOfCardEq->iA,linearIndependent_iff->eD,sum_prod_type->j9,sum_prod_type'->mc
open Bool renaming false_eq_true->cx,not_false->nK,not_true->nO
open Equiv renaming swap->nY
open Set renaming mem_image_of_mem->na,mem_singleton->hc,range->gS,singleton_subset_iff->mz
open Subtype renaming val_injective->mr
open Matrix renaming mulVec->h8,one_apply->nl,toLin'->jh
open ZMod renaming card->k8,castHom->k3,natCast_eq_zero_iff->gs,pow_card_sub_one_eq_one->lW
open AlgHom renaming id_apply->nr
open _root_ renaming add_assoc->jv,add_comm->et,add_mul->gh,add_smul->dw,add_zero->aW,basisOfLinearIndependentOfCardEqFinrank->hA,coe_basisOfLinearIndependentOfCardEqFinrank->eO,congrArg->au,congrFun->ao,decide_eq_true_iff->gG,decide_false->c3,decide_true->dO,dif_neg->jz,dif_pos->hu,eq_bot_iff->ft,eq_comm->gU,eq_neg_of_add_eq_zero_left->iC,eq_neg_of_add_eq_zero_right->gZ,eq_top_iff->eV,false_or->jx,finrank_bot->eA,finrank_span_singleton->gy,finrank_top->bF,if_neg->al,if_pos->aw,inf_le_left->fc,inv_mul_cancel₀->b4,le_antisymm->dk,le_of_eq->dP,le_of_lt->gT,le_refl->dR,le_rfl->el,le_sup_left->eg,le_sup_right->dG,le_trans->bM,lt_of_le_of_lt->ia,lt_of_le_of_ne->f9,lt_top_iff_ne_top->hg,lt_trans->jy,map_add->bY,map_mul->aL,map_neg->dS,map_one->bV,map_pow->de,map_prod->eM,map_smul->c5,map_sub->fh,map_sum->bN,map_zero->bH,mul_add->eC,mul_assoc->bk,mul_comm->bz,mul_eq_zero->gQ,mul_inv_cancel₀->es,mul_left_comm->jn,mul_ne_zero->ij,mul_neg->gi,mul_one->ci,mul_zero->ag,neg_eq_zero->eU,neg_mul->il,neg_neg->eX,neg_zero->bA,not_false_eq_true->h4,not_lt->eY,not_true_eq_false->f4,of_decide_eq_true->cf,one_mul->bK,one_pow->hw,one_smul->bI,pow_add->cr,pow_mul->cI,pow_ne_zero->fe,pow_succ->dH,pow_zero->ej,smul_add->cU,smul_eq_mul->du,smul_neg->fg,smul_smul->bu,smul_sub->gg,smul_zero->cb,sub_eq_add_neg->dN,sub_eq_zero->jt,sub_self->bJ,sub_zero->cB,true_and->dl,two_mul->cJ,zero_add->aQ,zero_mul->cq,zero_smul->dd,zero_sub->dQ
open _root_.MvPolynomial renaming C_eq_algebraMap->ds,C_mul_monomial->k5,X_pow_eq_monomial->hf,as_sum->ek,coeff_C_mul->c7,coeff_X_mul'->gb,coeff_monomial->dj,coeff_mul->fP,coeff_pderiv->eK,coeff_sum->fQ,coeff_zero->eL,isHomogeneous_C->b5,isHomogeneous_X->ji,isHomogeneous_zero->a1,mem_support_iff->ar,monomial_eq->fd,notMem_support_iff->fG,pderiv->aA,pderiv_C->hs,pderiv_C_mul->ig,pderiv_X->ht,pderiv_mul->eW,pderiv_one->ju,rename->a3,rename_C->eN,smul_eq_C_mul->dt,support_add->eB,support_mul->db,support_sum->fN
abbrev l:=ZMod 5
abbrev g:=ZMod
abbrev aa:=CommRing
abbrev ac:=MvPolynomial
abbrev ae:=List
abbrev aj:=Submodule
abbrev an:=Finset
abbrev bb:=Field
abbrev cR:=Fintype
abbrev cV:=Fact
abbrev d5:=Matrix
abbrev fS:=Polynomial
abbrev q {K V W:Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W] (e:V≃ₗ[K]W):=e.toLinearMap
lemma cu {K c d:Type*} [DivisionRing K] [AddCommGroup c] [Module K c]
 [AddCommGroup d] [Module K d] {f:c→ₗ[K] d} (h:dp f) (e:aj K c):
 U K (e.map f)=U K e:=(Submodule.equivMapOfInjective f h e).symm.finrank_eq
abbrev u (K:Type*) (r:ℕ):=Fin r->K
section
variable {K:Type*} [aa K]
def V {r:ℕ} (v:u K r):ac (Fin r) K:=∑c:Fin r,C (v c)*X c
lemma i5 {r:ℕ}:V (0:u K r)=0:=by simp[V]
lemma ja {r:ℕ} (c v:u K r):V (c+v)=V c+V v:=by{simp[V,gh,c6]}
lemma mQ {r:ℕ} (c v:u K r):V (c-v)=V c-V v:=by{simp[V,sub_mul,hP]}
lemma i6 {r:ℕ} (a:K) (v:u K r):V (a•v)=C a*V v:=by{simp[V,bt,bk]}
lemma mR {r:ℕ} {e:Type*} (c:an e) (f:e->u K r):V (∑d∈c,f d)=∑d∈c,V (f d):=by{
classical
induction c using b3 with
| empty=>simp[i5]
| insert a c h i=>rw[ce h,ja,i,ce h]}
lemma ec {r:ℕ} (c:Fin r):V (Z c (1:K))=X c:=by{
simp only[V];rw[cw c]
{simp}
{intro h _ e;simp[b8 e]}
{intro d;exact(d (aB c)).elim}}
lemma bZ {r:ℕ} (v:u K r):(V v).IsHomogeneous 1:=by unfold V;refine IsHomogeneous.sum _ _ _ λi _=>?_;simpa using (b5 (Fin r) (v i)).mul (ji K i)
def aF {r s:ℕ} (d:u K r→ₗ[K] u K s):ac (Fin r) K→ₐ[K] ac (Fin s) K:=MvPolynomial.aeval (λc:Fin r=>V (d (Z c 1)))
end
@[simp] lemma linSubst_X {K : Type*} [aa K] {r s : ℕ}
 (T:u K r→ₗ[K] u K s) (c:Fin r):
 aF T (X c)=V (T (Z c 1)):=by simp[aF]
@[simp] lemma linSubst_C {K : Type*} [aa K] {r s : ℕ}
 (T:u K r→ₗ[K] u K s) (a:K):
 aF T (C a)=C a:=by simp[aF]
lemma eS {K:Type*} [aa K] {r s:ℕ} (T:u K r→ₗ[K] u K s) (v:u K r):aF T (V v)=V (T v):=by{
have e:v=∑c:Fin r,v c•Z c (1:K):=by ext h;simp[aJ,dr]
have d:T v=∑c:Fin r,v c•T (Z c 1):=by{
conv_lhs=>rw[e]
rw[bN];refine aH rfl λc _=>c5 T (v c) _}
rw[V,bN,d,mR];refine aH rfl λc _=>by rw[aL,linSubst_C,linSubst_X,i6]}
section
variable {K:Type*} [aa K]
lemma i1 {r s t:ℕ} (c:u K s→ₗ[K] u K t) (d:u K r→ₗ[K] u K s):(aF c).comp (aF d)=aF (c.comp d):=by apply lM;intro e;simp[eS]
lemma jb {r:ℕ}:aF (LinearMap.id:u K r→ₗ[K] u K r)=AlgHom.id K _:=by{apply lM;intro c;simp[ec]}
lemma gq {r s:ℕ} (c:u K r≃ₗ[K] u K s) (f:ac (Fin r) K):aF (q c.symm) (aF (q c) f)=f:=by{have d:=AlgHom.congr_fun (i1 (q c.symm) (q c)) f;simpa[c.symm_comp_self,jb] using d}
lemma hG {r s:ℕ} (e:u K r→ₗ[K] u K s) {d:ℕ} {f:ac (Fin r) K} (i:f.IsHomogeneous d):(aF e f).IsHomogeneous d:=by{
rw[show f=∑m∈f.support,monomial m (coeff m f) from ek f,bN];refine IsHomogeneous.sum _ _ _ λm j=>?_;have k:e9 (1:Fin r->ℕ) m=d:=i (ar.mp j);rw[fd,aL,linSubst_C,jj,eM];have h:(∏c∈m.support,aF e (X c^m c)).IsHomogeneous (∑c∈m.support,m c):=by refine IsHomogeneous.prod _ _ _ λc _=>?_;rw[de,linSubst_X];simpa using (bZ (e (Z c 1))).pow (m c)
have n:∑c∈m.support,m c=d:=by simpa[bf,fr] using k
rw[n] at h;simpa using (b5 (Fin s) (coeff m f)).mul h}
lemma hd {r:ℕ} (c:Fin r) (v:u K r):aA c (V v)=C (v c):=by{
simp only[V,bN,ig,ht];rw[cw c]
{simp}
{intro h _ e;simp[Ne.symm e]}
{intro d;exact(d (aB c)).elim}}
lemma gu {r:ℕ} (c:Fin r) {e:ℕ}
 {f:ac (Fin r) K} (j:f.IsHomogeneous e):(aA c f).IsHomogeneous (e-1):=by{
rw[show f=∑m∈f.support,monomial m (coeff m f) from ek f,bN];refine IsHomogeneous.sum _ _ _ λm n=>?_;have i:e9 (1:Fin r->ℕ) m=e:=j (ar.mp n);rw[pderiv_monomial]
by_cases k:m c=0
{simp[k,a1]}
{
refine isHomogeneous_monomial _ ?_;have u:(m-bn c 1)+bn c 1=m:=by{
ext o;by_cases h:o=c
{subst h;simp;omega}
{simp[cs h]}}
have d:=au (e9 (1:Fin r->ℕ)) u;rw[bY,i,mo] at d;simp at d;rw[Finsupp.degree_eq_weight_one];exact Nat.eq_sub_of_add_eq d}}
lemma mA {r:ℕ} (h i:Fin r) (f:ac (Fin r) K):aA h (aA i f)=aA i (aA h f):=by{
induction f using fU with
| C a=>simp
| add p n e k=>simp[bY,e,k]
| mul_X p j e=>{
simp only[eW,ht,bY,e]
by_cases c:j=i<;>by_cases d:j=h
{subst c;subst d;simp}
{subst c;simp[d,dr]}
{subst d;simp[c,dr]}
{simp[c,d,dr]}}}
lemma mB {r h:ℕ} {f:ac (Fin r) K} (A:f.IsHomogeneous h):∑c:Fin r,X c*aA c f=C (h:K)*f:=by{
rw[show f=∑m∈f.support,monomial m (coeff m f) from ek f];simp only[bN,bt];rw[dM];refine aH rfl λm o=>?_;have x:∑c:Fin r,m c=h:=by have i:e9 (1:Fin r->ℕ) m=h:=A (ar.mp o);rw[bf,bp _ _ (λ_=>by simp)] at i;simpa using i
have y:∀c:Fin r,X c*aA c (monomial m (coeff m f))=C (m c:K)*monomial m (coeff m f):=by{
intro c;rw[pderiv_monomial]
by_cases n:m c=0
{simp[n]}
{
rw[bz,fd,fd];have z:(m-bn c 1)+bn c 1=m:=by{
ext k;by_cases j:k=c
{subst j;simp;omega}
{simp[cs j]}}
have u:((m-bn c 1).prod λd e=>(X d:ac (Fin r) K)^e)*X c=m.prod λd e=>X d^e:=by rw[show (X c:ac (Fin r) K)=(bn c 1).prod λd e=>X d^e by simp];exact(Finsupp.prod_add_index' (λ_=>ej _) (λ_ _ _=>cr _ _ _)).symm.trans (by rw[z])
rw[aL,bk,bk,u];ring}}
simp_rw [y];rw[<-fK,<-bN,<-nU,x]}
lemma lr {r s:ℕ} (d:u K r→ₗ[K] u K s) (h:Fin s) (f:ac (Fin r) K):aA h (aF d f)=∑c:Fin r,C (d (Z c 1) h)*aF d (aA c f):=by{
induction f using fU with
| C a=>simp
| add p y i o=>simp[bY,i,o,eC,c6]
| mul_X p e i=>{
simp only[aL,eW,linSubst_X,hd,ht];rw[i];have j:(∑c:Fin r,C (d (Z c 1) h)*aF d (aA c p))*V (d (Z e 1))=∑c:Fin r,C (d (Z c 1) h)*(aF d (aA c p)*V (d (Z e 1))):=by rw[fK];refine aH rfl λc _=>by ring
have k:∑c:Fin r,C (d (Z c 1) h)*aF d (p*algebraMap K (ac (Fin r) K) ((Z e (1:K):u K r) c))=aF d p*C (d (Z e 1) h):=by{
rw[cw e]
{simp[bz]}
{intro c _ n;simp[b8 n]}
{intro x;exact(x (aB e)).elim}}
rw[j];simp_rw [bY,aL,linSubst_X,eC,c6];congr 1;rw[<-k];refine aH rfl λc _=>?_;congr 1;rw[aL];congr 1;simp[dr,gU,apply_ite (aF d)]}}
def dm {r:ℕ} (c:aj K (u K r)):
 Ideal (ac (Fin r) K):=
 jp (V ''(c:Set (u K r)))
def aq {r:ℕ} (d:aj K (u K r)) (c:ℕ) (f:ac (Fin r) K):Prop:=f∈dm d^c
lemma dv {r:ℕ} (c:aj K (u K r)) (f:ac (Fin r) K):aq c 0 f:=by simp[aq]
lemma bd {r:ℕ} (e:aj K (u K r))
 {d c:ℕ} (h:d<=c) {f:ac (Fin r) K} (i:aq e c f):
 aq e d f:=
 my h i
lemma gd {r:ℕ} (d:aj K (u K r))
 {c:ℕ} {f e:ac (Fin r) K} (h:aq d c f) (i:aq d c e):
 aq d c (f+e):=ga _ h i
lemma gP {r:ℕ} (d:aj K (u K r))
 {c:ℕ} {f e:ac (Fin r) K} (h:aq d c f) (i:aq d c e):
 aq d c (f-e):=Ideal.sub_mem _ h i
lemma bh {r:ℕ} (d:aj K (u K r))
 {c:ℕ} (a:ac (Fin r) K) {f:ac (Fin r) K} (e:aq d c f):
 aq d c (a*f):=fF _ a e
lemma eh {r:ℕ} (c:aj K (u K r))
 {d e:ℕ} {f h:ac (Fin r) K} (i:aq c d f) (j:aq c e h):
 aq c (d+e) (f*h):=by{rw[aq,cr];exact h0 i j}
lemma gD {r:ℕ} {c:aj K (u K r)}
 {v:u K r} (d:v∈c):aq c 1 (V v):=by{rw[aq,pow_one];exact fp ⟨v,d,rfl⟩}
lemma b6 {r s:ℕ} (c:u K r→ₗ[K] u K s) (d:aj K (u K r)) (e:ℕ)
 {f:ac (Fin r) K} (h:aq d e f):
 aq (d.map c) e (aF c f):=by{
have i:n1 (aF c).toRingHom (dm d)<=dm (d.map c):=by rw[Ideal.map_le_iff_le_comap];refine kW.mpr ?_;rintro _ ⟨v,j,rfl⟩;change aF c (V v)∈dm (d.map c);rw[eS];exact fp ⟨c v,⟨v,j,rfl⟩,rfl⟩
have k:n1 (aF c).toRingHom (dm d^e)<=dm (d.map c)^e:=by rw[Ideal.map_pow];exact Ideal.pow_right_mono i e
exact k (Ideal.mem_map_of_mem _ h)}
lemma cn {r:ℕ} (d:an (Fin r)) (x:ℕ) (f:ac (Fin r) K):let u:=cp K ((λc:Fin r=>Z c (1:K)) ''(d:Set (Fin r)))
 aq u x f ↔∀m∈f.support,x<=∑c∈d,m c:=by{
intro u;have ag:dm u=jp ((λc:Fin r=>(X c:ac (Fin r) K)) ''(d:Set (Fin r))):=by{
apply dk
{
refine kW.mpr ?_;rintro _ ⟨v,au,rfl⟩
induction au using dU with
| mem i e=>{
rcases e with⟨c,o,rfl⟩
rw[ec];exact fp ⟨c,o,rfl⟩}
| zero=>rw[i5];exact kR _
| add i N _ _ e n=>rw[ja];exact ga _ e n
| smul a i _ e=>rw[i6];exact fF _ _ e}
{refine kW.mpr ?_;rintro _ ⟨c,o,rfl⟩;change X c∈dm u;rw[<-ec];exact fp ⟨Z c 1,cl ⟨c,o,rfl⟩,rfl⟩}}
rw[aq,ag];set O:Ideal (ac (Fin r) K):=jp ((λc:Fin r=>(X c:ac (Fin r) K)) ''(d:Set (Fin r)));have M:∀(p z:ac (Fin r) K) (F D:ℕ),(∀m∈p.support,F<=∑c∈d,m c)->(∀m∈z.support,D<=∑c∈d,m c)->∀m∈(p*z).support,F+D<=∑c∈d,m c:=by intro p z F D ai ao m h;obtain⟨m₁,Y,m₂,am,rfl⟩:=c9.mp (db p z h);simp only[dq,c6];exact add_le_add (ai m₁ Y) (ao m₂ am)
constructor
{
intro W;suffices∀k:ℕ,∀L∈O^k,∀m∈L.support,k<=∑c∈d,m c from this x f W;intro k;induction k with
| zero=>intro _ _ _ _;omega
| succ k A=>{
intro L J;rw[dH] at J;refine iw J ?_ ?_
{
intro a y b S;refine M a b k 1 (A a y) ?_;have Q:∀m∈b.support,1<=∑c∈d,m c:=by{
refine dU ?_ (by intro m h;simp at h) ?_ ?_ S
{
rintro _ ⟨c,o,rfl⟩ m h;have ab:m=bn c 1:=by by_contra V;exact(ar.mp h) (by rw[coeff_X,al (Ne.symm V)])
rw[ab,cw c (λj _ hj=>by simp[cs hj])
 (λU=>(U o).elim)];simp}
{
intro i N _ _ e n m h;rcases dD.mp (eB h) with G | E
{exact e m G}
{exact n m E}}
{intro ap i _ e m h;exact bM (by omega:1<=0+1) (M ap i 0 1 (λ_ _=>by omega) e m h)}}
exact Q}
{
intro i N e n m h;rcases dD.mp (eB h) with G | E
{exact e m G}
{exact n m E}}}}
{
intro P;rw[show f=∑m∈f.support,monomial m (coeff m f) from ek f];refine kX _ λm h=>?_;have ad:x<=∑c∈d,m c:=P m h;have ak:∀(B:an (Fin r)),B ⊆ d->(∏c∈B,(X c:ac (Fin r) K)^m c)∈O^(∑c∈B,m c):=by{
intro B;classical
induction B using b3 with
| empty=>intro _;simp
| insert a B y A=>{
intro H;rw[ep y,ce y,cr];exact h0 (Ideal.pow_mem_pow (fp (na _ (H (cD a B)))) (m a)) (A (λi e=>H (ew e)))}}
have ah:(m.prod λc T=>(X c:ac (Fin r) K)^T)=(∏c∈af \ d,(X c:ac (Fin r) K)^m c)*(∏c∈d,(X c:ac (Fin r) K)^m c):=by rw[hC m (fE _) _ (λ_ _=>ej _),bz,<-m4 (Finset.disjoint_sdiff)];congr 1;ext c;simp[em]
rw[fd,ah,<-bk];exact fF _ _ (my ad (ak d (Finset.Subset.refl _)))}}
end
lemma jD {K:Type*} [bb K] {r:ℕ} (j:aj K (u K r)):∃(E:u K r≃ₗ[K] u K r),j.map (q E)=cp K ((λc:Fin r=>Z c (1:K)) ''((af.filter λc:Fin r=>c.val<U K j):Set (Fin r))):=by{
classical
by_cases ai:r=0
{
subst ai;refine⟨LinearEquiv.refl K (u K 0),?_⟩;apply dk
{rintro _ ⟨v,_,rfl⟩;rw[Subsingleton.elim v 0];exact ap _}
{refine eR.mpr ?_;rintro _ ⟨c,_,_⟩;exact fO c}}
let d:=U K j;have av:d<=r:=by have:=dz j;rwa[a5] at this
obtain⟨n,G⟩:=g1 j;have Q:U K n=r-d:=by have N:=df j n;rw[G.sup_eq_top,G.inf_eq_bot,bF,eA,a5] at N;omega
let i:dF (Fin d) K j:=(h5 K j).reindex (iA (by simp[d]));let y:dF (Fin (r-d)) K n:=(h5 K n).reindex (iA (by simp[Q]));let x:Fin r->u K r:=λc=>
 if z:c.val<d then (i ⟨c.val,z⟩:u K r)
 else (y ⟨c.val-d,by omega⟩:u K r)
have ak:LinearIndependent K x:=by{
rw[eD];intro k ab;let o:u K r:=∑c:Fin d,k ⟨c.val,by omega⟩•(i c:u K r);let A:u K r:=∑e:Fin (r-d),k ⟨d+e.val,by omega⟩•(y e:u K r);have H:o+A=0:=by{
have:∑c:Fin r,k c•x c=o+A:=by{
rw[<-fv af (λc:Fin r=>c.val<d)];congr 1
{refine cE (λc h=>⟨c.val,(ad.mp h).2⟩) (λ_ _=>aB _) (λ_ _ _ _ z=>Fin.ext (by simpa using au Fin.val z)) (λe _=>⟨⟨e.val,by omega⟩,by simp[e.2],rfl⟩) (λc h=>by simp[x,(ad.mp h).2])}
{
refine cE (λc h=>⟨c.val-d,by have:=(ad.mp h).2;simp at this;omega⟩) (λ_ _=>aB _) (λa P b V z=>by{
have aq:¬a.val<d:=by simpa using (ad.mp P).2
have ar:¬b.val<d:=by simpa using (ad.mp V).2
have D:=au Fin.val z;dsimp at D;exact Fin.ext (by omega)}) (λe _=>⟨⟨d+e.val,by omega⟩,by simp,Fin.ext (by dsimp;omega)⟩) (λc h=>by
have T:¬c.val<d:=by simpa using (ad.mp h).2
simp only[x,T,↓reduceDIte];congr 2;exact Fin.ext (by dsimp;omega))}}
exact this.symm.trans ab}
have O:o∈j:=bq _ λc _=>ay _ _ (i c).2;have am:A∈n:=bq _ λe _=>ay _ _ (y e).2;have M:o=0:=by{
have ah:o∈n:=by rw[iC H];exact bP _ am
exact(eG K).mp (G.inf_eq_bot ▸ ⟨O,ah⟩)}
have ao:A=0:=by rwa[M,aQ] at H
have W:∀c:Fin d,k ⟨c.val,by omega⟩=0:=by have F:∑c:Fin d,k ⟨c.val,by omega⟩•i c=0:=Subtype.ext (by simpa[o] using M);exact eD.mp i.linearIndependent _ F
have al:∀e:Fin (r-d),k ⟨d+e.val,by omega⟩=0:=by have F:∑e:Fin (r-d),k ⟨d+e.val,by omega⟩•y e=0:=Subtype.ext (by simpa[A] using ao);exact eD.mp y.linearIndependent _ F
intro c
by_cases h:c.val<d
{exact W ⟨c.val,h⟩}
{have:=al ⟨c.val-d,by omega⟩;convert this using 2;exact Fin.ext (by dsimp;omega)}}
haveI:Nonempty (Fin r):=⟨⟨0,by omega⟩⟩
let b:dF (Fin r) K (u K r):=
 hA ak (by simp)
have J:∀c:Fin r,b.equivFun (b c)=Z c 1:=by intro c;ext e;rw[dF.equivFun_self b c e];simp[dr,gU]
let E:u K r≃ₗ[K] u K r:=b.equivFun;refine⟨E,?_⟩;apply dk
{
rintro _ ⟨v,D,rfl⟩;have Y:v=∑c:Fin d,(i.repr ⟨v,D⟩ c)•(i c:u K r):=by have S:=au Subtype.val (i.sum_repr ⟨v,D⟩);simpa only[AddSubmonoidClass.coe_finset_sum,SetLike.val_smul] using S.symm
change E v∈_;rw[Y,bN];refine bq _ λc _=>?_;rw[c5];refine ay _ _ ?_;have ag:(i c:u K r)=b ⟨c.val,by omega⟩:=by simp only[b,eO,x,c.2,↓reduceDIte]
rw[ag];change b.equivFun (b ⟨c.val,by omega⟩)∈_;rw[J];exact cl (na _ (by show (⟨c.val,by omega⟩:Fin r)∈_;simp[show c.val<U K j from c.2]))}
{
refine eR.mpr ?_;rintro _ ⟨c,h,rfl⟩;have L:c.val<d:=(ad.mp h).2;refine⟨b c,?_,?_⟩
{simp only[b,eO,x,L,↓reduceDIte];exact(i ⟨c.val,L⟩).2}
{exact J c}}}
open scoped Classical in
set_option maxHeartbeats 400000 in
lemma ly {K:Type*} [bb K] {r:ℕ} (e:aj K (u K r))
 {v:u K r} (H:v≠0) {y:ℕ} {L:ac (Fin r) K}
 (bg:aq e y (V v*L)):
 aq e (if v∈e then y-1 else y) L:=by{
classical
let d:=U K e
have b3:d<=r:=by have:=dz e;rwa[a5] at this
by_cases z:v∈e
{
simp only[z,↓reduceIte]
have bc:0<d:=Module.finrank_pos_iff.mpr ⟨⟨⟨v,z⟩,0,λaA=>H (au Subtype.val aA)⟩⟩;let ak:aj K e:=cp K ({⟨v,z⟩}:Set e);obtain⟨ab,aN⟩:=g1 ak;obtain⟨T,aT⟩:=g1 e
have bC:U K ab=d-1:=by have E:U K ak=1:=gy (K:=K) (v:=(⟨v,z⟩:e)) (λaA=>H (au Subtype.val aA));have G:=df ak ab;rw[aN.sup_eq_top,aN.inf_eq_bot,bF,eA,E] at G;omega
have bI:U K T=r-d:=by have G:=df e T;rw[aT.sup_eq_top,aT.inf_eq_bot,bF,eA,a5] at G;omega
let am:aj K (u K r):=ab.map e.subtype
have bE:U K am=d-1:=by rw[cu mr];exact bC
obtain⟨A,-⟩:∃_:dF (Fin (d-1)) K am,True:=⟨iy K am bE,trivial⟩;obtain⟨ag,-⟩:∃_:dF (Fin (r-d)) K T,True:=⟨iy K T bI,trivial⟩
let x:Fin r->u K r:=λc=>
 if J:c.val=0 then v
 else if E:c.val<d then (A ⟨c.val-1,by have:=c.2;omega⟩:u K r)
 else (ag ⟨c.val-d,by have bZ:c.val<r:=c.2;omega⟩:u K r)
have aU:LinearIndependent K x:=by{
rw[eD];intro o aZ;let k:u K r:=o ⟨0,by omega⟩•v;let n:u K r:=∑c:Fin (d-1),o ⟨c.val+1,by omega⟩•(A c:u K r);let M:u K r:=∑h:Fin (r-d),o ⟨d+h.val,by omega⟩•(ag h:u K r)
have ax:k+n+M=0:=by{
have G:∑c:Fin r,o c•x c=k+n+M:=by{
rw[<-fv af (λc:Fin r=>c.val<d)];congr 1
{
rw[<-fv (af.filter λc:Fin r=>c.val<d) (λc:Fin r=>c.val=0)]
congr 1
{
rw[cw ⟨0,by omega⟩]
{simp[k,x]}
{
intro c j aC
have:=(ad.mp j).2;exact(aC (Fin.ext this)).elim}
{intro O;exfalso;exact O (by simp[bc])}}
{
refine cE (λc j=>⟨c.val-1,by{have:=ad.mp j;have:=ad.mp this.1;omega}⟩) (λ_ _=>aB _) (λa ai b ah P=>by{have bi:=(ad.mp ai).2;have bQ:=(ad.mp ah).2;have H:=au Fin.val P;dsimp at H;exact Fin.ext (by omega)}) (λh _=>⟨⟨h.val+1,by omega⟩,by simp[show h.val+1<d by omega],rfl⟩) (λc j=>by
have E:=(ad.mp (ad.mp j).1).2;have J:=(ad.mp j).2;simp only[x,J,E,↓reduceIte,↓reduceDIte];congr 3;exact Fin.ext (by dsimp;omega))}}
{
refine cE (λc j=>⟨c.val-d,by have:=(ad.mp j).2;simp at this;omega⟩) (λ_ _=>aB _) (λa ai b ah P=>by{
have bi:¬a.val<d:=by simpa using (ad.mp ai).2
have bQ:¬b.val<d:=by simpa using (ad.mp ah).2
have H:=au Fin.val P;dsimp at H;exact Fin.ext (by omega)}) (λh _=>⟨⟨d+h.val,by omega⟩,by simp,Fin.ext (by dsimp;omega)⟩) (λc j=>by
have bp:¬c.val<d:=by simpa using (ad.mp j).2
have J:c.val≠0:=by omega
simp only[x,J,bp,↓reduceIte,↓reduceDIte];congr 2;exact Fin.ext (by dsimp;omega))}}
exact G.symm.trans aZ}
have bW:∀c:Fin (d-1),(A c:u K r)∈e:=λc=>by obtain⟨W,_,aw⟩:=(A c).2;exact aw ▸ W.2
have bd:n∈am:=bq _ λc _=>ay _ _ (A c).2;have aP:n∈e:=by obtain⟨W,_,aw⟩:=bd;exact aw ▸ W.2
have bA:k+n∈e:=aE _ (ay _ _ z) aP;have bx:M∈T:=bq _ λh _=>ay _ _ (ag h).2
have S:k+n=0:=by{
have:k+n∈T:=by rw[iC ax];exact bP _ bx
exact(eG K).mp (aT.inf_eq_bot ▸ ⟨bA,this⟩)}
have a6:M=0:=by rwa[S,aQ] at ax
have ba:(⟨k,ay _ _ z⟩:e)∈ak:=ay _ _ (cl (hc _))
have bw:(⟨n,aP⟩:e)∈ab:=by obtain⟨W,bS,bB⟩:=bd;have:W=⟨n,aP⟩:=Subtype.ext bB;exact this ▸ bS
have aD:k=0:=by have:(⟨k,ay _ _ z⟩:e)=-⟨n,aP⟩:=Subtype.ext (iC S);have O:(⟨k,ay _ _ z⟩:e)∈ab:=this ▸ bP _ bw;have aA:(⟨k,ay _ _ z⟩:e)=0:=(eG K).mp (aN.inf_eq_bot ▸ (show (⟨k,ay _ _ z⟩:e)∈ak ⊓ ab from ⟨ba,O⟩));exact au Subtype.val aA
have aK:n=0:=by rwa[aD,aQ] at S
have aR:o ⟨0,by omega⟩=0:=(smul_eq_zero.mp aD).resolve_right H
have aV:∀c:Fin (d-1),o ⟨c.val+1,by omega⟩=0:=by{
let bh:Fin (d-1)->K:=λc=>o ⟨c.val+1,by omega⟩
have bL:∑c:Fin (d-1),bh c•A c=0:=by apply Subtype.ext;change ((∑c:Fin (d-1),bh c•A c:am):u K r)=0;rw[g9];exact aK
intro c;have:=au (λa9=>A.repr a9 c) bL;rw[bN,lZ,bH,mO] at this;simpa[c5,dF.repr_self,iL] using this}
have aX:∀h:Fin (r-d),o ⟨d+h.val,by omega⟩=0:=by{
let bf:Fin (r-d)->K:=λh=>o ⟨d+h.val,by omega⟩
have bj:∑h:Fin (r-d),bf h•ag h=0:=by apply Subtype.ext;change ((∑h:Fin (r-d),bf h•ag h:T):u K r)=0;rw[g9];exact a6
intro h;have:=au (λa9=>ag.repr a9 h) bj;rw[bN,lZ,bH,mO] at this;simpa[c5,dF.repr_self,iL] using this}
intro c
by_cases J:c.val=0
{convert aR using 2;exact Fin.ext J}
{
by_cases E:c.val<d
{convert aV ⟨c.val-1,by omega⟩ using 2;exact Fin.ext (by dsimp;omega)}
{convert aX ⟨c.val-d,by omega⟩ using 2;exact Fin.ext (by dsimp;omega)}}}
haveI:Nonempty (Fin r):=⟨⟨0,by omega⟩⟩
let b:dF (Fin r) K (u K r):=hA aU (by rw[m9,a5])
have Q:∀c:Fin r,b.equivFun (b c)=Z c 1:=by intro c;ext h;rw[dF.equivFun_self b c h];simp[dr,gU]
let i:u K r≃ₗ[K] u K r:=b.equivFun;let F:an (Fin r):=af.filter λc:Fin r=>c.val<d
have az:e.map (q i)=cp K ((λc:Fin r=>Z c (1:K)) ''(F:Set (Fin r))):=by{
apply dk
{
rintro _ ⟨w,aO,rfl⟩
have bz:(⟨w,aO⟩:e)∈ak ⊔ ab:=by rw[aN.sup_eq_top];trivial
obtain⟨b5,bm,Y,bM,bT⟩:=Submodule.mem_sup.mp bz;obtain⟨t,aG⟩:=hD.mp bm;have a0:(Y:u K r)∈am:=⟨Y,bM,rfl⟩
have bs:(Y:u K r)=∑c:Fin (d-1),A.repr ⟨(Y:u K r),a0⟩ c•(A c:u K r):=by have:=au Subtype.val (A.sum_repr ⟨(Y:u K r),a0⟩);rw[g9] at this;exact this.symm
have a1:w=t•v+∑c:Fin (d-1),A.repr ⟨(Y:u K r),a0⟩ c•(A c:u K r):=by have:=au Subtype.val bT;rw[<-aG] at this;change t•v+(Y:u K r)=w at this;rw[bs] at this;exact this.symm
rw[a1,bY,c5,bN];refine aE _ (ay _ _ ?_) (bq _ λc _=>?_)
{
have:v=b ⟨0,by omega⟩:=by simp only[b,eO,x,↓reduceDIte]
rw[this];change b.equivFun (b ⟨0,by omega⟩)∈_;rw[Q];exact cl ⟨⟨0,by omega⟩,by simp[F,bc],rfl⟩}
{
rw[c5];refine ay _ _ ?_
have:(A c:u K r)=b ⟨c.val+1,by omega⟩:=by simp only[b,eO,x,show c.val+1≠0 by omega,show c.val+1<d by omega,↓reduceDIte,i0,Fin.eta]
rw[this];change b.equivFun (b ⟨c.val+1,by omega⟩)∈_;rw[Q];exact cl ⟨⟨c.val+1,by omega⟩,by simp[F];omega,rfl⟩}}
{
refine eR.mpr ?_
rintro _ ⟨c,j,rfl⟩;have aH:c.val<d:=(ad.mp j).2;refine⟨b c,?_,Q c⟩;simp only[b,eO,x]
by_cases J:c.val=0
{simpa[J] using z}
{
simp only[J,aH,↓reduceIte,↓reduceDIte]
obtain⟨W,_,aw⟩:=(A ⟨c.val-1,by omega⟩).2;exact aw ▸ W.2}}}
have aY:i v=Z ⟨0,by omega⟩ (1:K):=by{
have:v=b ⟨0,by omega⟩:=by simp only[b,eO,x,↓reduceDIte]
rw[this];exact Q ⟨0,by omega⟩}
have ao:aq (e.map (q i)) y (X ⟨0,by omega⟩*aF (q i) L):=by have:=b6 (q i) e y bg;rw[aL,eS] at this;change aq (e.map (q i)) y (V (i v)*aF (q i) L) at this;rwa[aY,ec] at this
rw[az] at ao;have a3:=(cn F y _).mp ao
have a4:aq (e.map (q i)) (y-1) (aF (q i) L):=by{
rw[az];apply (cn F (y-1) _).mpr;intro m O
have aS:bn (⟨0,by omega⟩:Fin r) 1+m∈(X (⟨0,by omega⟩:Fin r)*aF (q i) L).support:=by rw[ar,gb];simpa[fy] using ar.mp O
have a7:=a3 _ aS;simp only[dq,c6] at a7
have bG:∑c∈F,bn (⟨0,by omega⟩:Fin r) (1:ℕ) c=1:=by{
rw[cw ⟨0,by omega⟩]
{simp}
{intro c _ j;simp[cs j]}
{intro bt;exfalso;exact bt (by simp[F,bc])}}
omega}
have av:=b6 (q i.symm) (e.map (q i)) (y-1) a4;rw[gq] at av
have a8:(e.map (q i)).map (q i.symm)=e:=by ext w;simp[b0]
rwa[a8] at av}
{
simp only[z,↓reduceIte]
have D:d<r:=by{
by_contra bV
have bD:e=⊤:=jI (by{have:=dz e;rw[a5] at this ⊢;omega})
exact z (bD ▸ trivial)}
let N:dF (Fin d) K e:=iy K e rfl;let aM:aj K (u K r):=e ⊔ cp K {v};obtain⟨al,a2⟩:=g1 aM
have bk:U K aM=d+1:=by{
have bv:e ⊓ cp K {v}=⊥:=by{
ext w;simp only[km,hD,eG];constructor
{
rintro⟨bK,t,rfl⟩
by_cases aG:t=0
{simp[aG]}
{exfalso;exact z (by simpa[aG] using ay e t⁻¹ bK)}}
{rintro rfl;exact⟨ap _,0,by simp⟩}}
have G:=df e (cp K {v});rw[bv,eA,gy H] at G;exact G}
have bR:U K al=r-d-1:=by have G:=df aM al;rw[a2.sup_eq_top,a2.inf_eq_bot,bF,eA,a5,bk] at G;omega
let aI:dF (Fin (r-d-1)) K al:=iy K al bR
let x:Fin r->u K r:=λc=>
 if E:c.val<d then (N ⟨c.val,E⟩:u K r)
 else if aJ:c.val=d then v
 else (aI ⟨c.val-d-1,by omega⟩:u K r)
have aU:LinearIndependent K x:=by{
rw[eD];intro o aZ;let k:u K r:=∑c:Fin d,o ⟨c.val,by omega⟩•(N c:u K r);let n:u K r:=o ⟨d,D⟩•v;let M:u K r:=∑h:Fin (r-d-1),o ⟨d+1+h.val,by omega⟩•(aI h:u K r)
have ax:k+n+M=0:=by{
have G:∑c:Fin r,o c•x c=k+n+M:=by{
rw[<-fv af (λc:Fin r=>c.val<d),jv];congr 1
{refine cE (λc j=>⟨c.val,(ad.mp j).2⟩) (λ_ _=>aB _) (λ_ _ _ _ P=>Fin.ext (by simpa using au Fin.val P)) (λh _=>⟨⟨h.val,by omega⟩,by simp[h.2],rfl⟩) (λc j=>by simp[x,(ad.mp j).2])}
{
rw[<-fv (af.filter λc:Fin r=>¬c.val<d) (λc:Fin r=>c.val=d)]
congr 1
{
rw[cw ⟨d,D⟩]
{simp[n,x]}
{intro c j aC;exact(aC (Fin.ext (ad.mp j).2)).elim}
{intro O;exfalso;exact O (by simp)}}
{
refine cE (λc j=>⟨c.val-d-1,by{have:=ad.mp j;have:=ad.mp this.1;omega}⟩) (λ_ _=>aB _) (λa ai b ah P=>by{have bU:¬a.val<d:=(ad.mp (ad.mp ai).1).2;have bX:a.val≠d:=(ad.mp ai).2;have b2:¬b.val<d:=(ad.mp (ad.mp ah).1).2;have b1:b.val≠d:=(ad.mp ah).2;have H:=au Fin.val P;dsimp at H;exact Fin.ext (by omega)}) (λh _=>⟨⟨d+1+h.val,by omega⟩,by simp;omega,Fin.ext (by dsimp;omega)⟩) (λc j=>by
have E:¬c.val<d:=(ad.mp (ad.mp j).1).2;have aJ:c.val≠d:=(ad.mp j).2;simp only[x,E,aJ,↓reduceDIte,↓reduceIte];congr 2;exact Fin.ext (by dsimp;omega))}}}
exact G.symm.trans aZ}
have br:k+n∈aM:=aE _ (gv (bq _ λc _=>ay _ _ (N c).2)) (iB (ay _ _ (cl (hc _))));have bl:M∈al:=bq _ λh _=>ay _ _ (aI h).2
have S:k+n=0:=by{
have:k+n∈al:=by rw[iC ax];exact bP _ bl
exact(eG K).mp (a2.inf_eq_bot ▸ ⟨br,this⟩)}
have a6:M=0:=by rwa[S,aQ] at ax
have aK:n=0:=by{
have ba:k∈e:=bq _ λc _=>ay _ _ (N c).2;by_contra aC;have bO:o ⟨d,D⟩≠0:=λJ=>aC (by simp[n,J])
have bJ:v∈e:=by have:o ⟨d,D⟩•v=-k:=gZ S;have E:=ay e (o ⟨d,D⟩)⁻¹ (this ▸ bP _ ba);simpa[bu,b4 bO] using E
exact z bJ}
have aD:k=0:=by rwa[aK,aW] at S
have aR:∀c:Fin d,o ⟨c.val,by omega⟩=0:=eD.mp N.linearIndependent _ (Subtype.ext (by simpa[k] using aD));have aV:o ⟨d,D⟩=0:=(smul_eq_zero.mp aK).resolve_right H;have aX:∀h:Fin (r-d-1),o ⟨d+1+h.val,by omega⟩=0:=eD.mp aI.linearIndependent _ (Subtype.ext (by simpa[M] using a6));intro c
by_cases E:c.val<d
{exact aR ⟨c.val,E⟩}
{
by_cases aJ:c.val=d
{convert aV using 2;exact Fin.ext aJ}
{convert aX ⟨c.val-d-1,by omega⟩ using 2;exact Fin.ext (by dsimp;omega)}}}
haveI:Nonempty (Fin r):=⟨⟨d,D⟩⟩
let b:dF (Fin r) K (u K r):=hA aU (by rw[m9,a5])
have Q:∀c:Fin r,b.equivFun (b c)=Z c 1:=by intro c;ext h;rw[dF.equivFun_self b c h];simp[dr,gU]
let i:u K r≃ₗ[K] u K r:=b.equivFun;let F:an (Fin r):=af.filter λc:Fin r=>c.val<d
have az:e.map (q i)=cp K ((λc:Fin r=>Z c (1:K)) ''(F:Set (Fin r))):=by{
apply dk
{
rintro _ ⟨w,aO,rfl⟩
have a1:w=∑c:Fin d,N.repr ⟨w,aO⟩ c•(N c:u K r):=by have:=au Subtype.val (N.sum_repr ⟨w,aO⟩);rw[g9] at this;exact this.symm
rw[a1,bN];refine bq _ λc _=>?_;rw[c5];refine ay _ _ ?_;have:(N c:u K r)=b ⟨c.val,by omega⟩:=by simp only[b,eO,x,c.2,↓reduceDIte]
rw[this];change b.equivFun (b ⟨c.val,by omega⟩)∈_;rw[Q];exact cl ⟨⟨c.val,by omega⟩,by simp[F,c.2],rfl⟩}
{
refine eR.mpr ?_
rintro _ ⟨c,j,rfl⟩;have aH:c.val<d:=(ad.mp j).2;refine⟨b c,?_,Q c⟩;simp only[b,eO,x,aH,↓reduceDIte];exact(N ⟨c.val,aH⟩).2}}
have aY:i v=Z ⟨d,D⟩ (1:K):=by{
have:v=b ⟨d,D⟩:=by simp only[b,eO,x,lt_irrefl,↓reduceDIte,↓reduceIte]
rw[this];exact Q ⟨d,D⟩}
have ao:aq (e.map (q i)) y (X ⟨d,D⟩*aF (q i) L):=by have:=b6 (q i) e y bg;rw[aL,eS] at this;change aq (e.map (q i)) y (V (i v)*aF (q i) L) at this;rwa[aY,ec] at this
rw[az] at ao;have a3:=(cn F y _).mp ao
have a4:aq (e.map (q i)) y (aF (q i) L):=by{
rw[az];apply (cn F y _).mpr;intro m O
have aS:bn (⟨d,D⟩:Fin r) 1+m∈(X (⟨d,D⟩:Fin r)*aF (q i) L).support:=by rw[ar,gb];simpa[fy] using ar.mp O
have a7:=a3 _ aS;simp only[dq,c6] at a7
have bG:∑c∈F,bn (⟨d,D⟩:Fin r) (1:ℕ) c=0:=bo λc j=>by{
have:c≠⟨d,D⟩:=λP=>by have be:=(ad.mp j).2;rw[P] at be;exact lt_irrefl _ be
simp[cs this]}
omega}
have av:=b6 (q i.symm) (e.map (q i)) y a4;rw[gq] at av
have a8:(e.map (q i)).map (q i.symm)=e:=by ext w;simp[b0]
rwa[a8] at av}}
lemma i7 {K:Type*} [aa K] {r:ℕ} (c:aj K (u K r)) (e:Fin r) {d:ℕ} {f:ac (Fin r) K} (i:aq c d f):aq c (d-1) (aA e f):=by{
induction d generalizing f with
| zero=>exact dv _ _
| succ d j=>{
rw[aq,dH] at i;refine iw i ?_ (λD E y A=>by rw[bY];exact gd _ y A);intro a h b x;rw[eW];have k:aq c d (aA e a*b):=by{
have z:=j h;have n:aq c 1 b:=by rw[aq,pow_one];exact x
exact bd c (by omega) (eh c z n)}
have o:aq c d (a*aA e b):=by rw[bz];exact bh c (aA e b) (by simpa[aq] using h)
exact gd c k o}}
lemma io {K:Type*} [bb K] {r i d:ℕ}
 {j:aj K (u K r)} {f:ac (Fin r) K}
 (F:f.IsHomogeneous i) (D:aq j d f) (G:i<d):f=0:=by{
obtain⟨e,x⟩:=jD j;let h:=af.filter λc:Fin r=>c.val<U K j;have n:=b6 (q e) j d D;rw[x] at n;have A:∀m∈(aF (q e) f).support,d<=∑c∈h,m c:=(cn h d _).mp n;have y:=hG (q e) F;have E:aF (q e) f=0:=by{
by_contra z;obtain⟨m,o⟩:=hF.mpr (support_eq_empty.not.mpr z);have H:d<=∑c∈h,m c:=A m o;have L:∑c∈h,m c<=∑c:Fin r,m c:=Finset.sum_le_sum_of_subset_of_nonneg (fE h) (λ_ _ _=>ch _);have J:∑c:Fin r,m c=i:=by have k:e9 (1:Fin r->ℕ) m=i:=y (ar.mp o);rw[bf,bp _ _ (λ_=>by simp)] at k;simpa using k
omega}
rw[<-gq e f,E,bH]}
section
variable {K:Type*} [aa K]
open scoped Classical in
def z {r:ℕ} (c:ae (u K r)) (d:aj K (u K r)):ℕ:=(c.filter (λv=>decide (v ∉ d))).length
lemma bS {r:ℕ} (c:aj K (u K r)):z ([]:ae (u K r)) c=0:=by{classical simp[z]}
open scoped Classical in
lemma aI {r:ℕ} (a:u K r) (e:ae (u K r)) (c:aj K (u K r)):z (a::e) c=(if a∈c then 0 else 1)+z e c:=by{
by_cases d:a∈c
{simp[z,d]}
{simp[z,d,et]}}
def cQ {r:ℕ} (d:ae (u K r)) (e:ℕ):aj K (ac (Fin r) K):=cp K {f |∃I:an (Fin d.length),I.card=e/\cp K (gS λc:{c:Fin d.length // c ∉ I}=>d.get c.1)=⊤/\f=∏c∈I,V (d.get c)}
lemma aR {r:ℕ} (d:ae (u K r)) (e:ℕ) {f:ac (Fin r) K} (i:f∈cQ d e):f.IsHomogeneous e:=by refine dU ?_ (a1 _ _ _) (λ_ _ _ _ hx hy=>hx.add hy) (λa _ _ hx=>by simpa[bs] using (b5 _ a).mul hx) i;rintro _ ⟨I,h,_,rfl⟩;have:=IsHomogeneous.prod I (λc=>V (d.get c)) (λ_=>1) (λc _=>bZ _);simpa[h] using this
end
lemma bx {K:Type*} [bb K] {r:ℕ} (d:ae (u K r)) (x:ℕ) (e:aj K (u K r))
 {f:ac (Fin r) K} (G:f∈cQ d x):
 aq e (x+(r-U K e)-z d e) f:=by{
classical
refine dU ?_ (by simp[aq]) (λ_ _ _ _ j F=>gd _ j F) (λa _ _ j=>by rw[bs];exact bh _ _ j) G;rintro _ ⟨I,H,M,rfl⟩;let k:=I.filter λc=>d.get c ∉ e;let i:=(af \ I).filter λc=>d.get c ∉ e;have au:k.card+i.card=z d e:=by{
have N:Disjoint k i:=iQ.mpr λc Z ai=>
 (kF.mp (ad.mp ai).1).2 (ad.mp Z).1
have O:k ∪ i=af.filter (λc:Fin d.length=>d.get c ∉ e):=by ext c;simp only[k,i,dD,ad,aB,kF,dl];tauto
rw[<-lL N,O];clear k i N O I H M G f x
induction d with
| nil=>simp[bS]
| cons a d E=>{
rw[aI];have ab:(af.filter λc:Fin (a::d).length=>(a::d).get c ∉ e).card=(if a∈e then 0 else 1)+(af.filter λc:Fin d.length=>d.get c ∉ e).card:=by{
rw[Fin.univ_succ,Finset.cons_eq_insert,hU]
by_cases y:a∈e
{
simp only[y,f4,↓reduceIte,fk,hq,kb,aQ];have D:(af.map (gc d.length)).filter (λc=>(a::d)[c.val] ∉ e)=(af.filter λc:Fin d.length=>d[c.val] ∉ e).map (gc d.length):=by{
ext Q;simp only[ad,bX,aB,dl];constructor
{rintro⟨⟨c,rfl⟩,h⟩;exact⟨c,h,rfl⟩}
{rintro⟨c,h,rfl⟩;exact⟨⟨c,rfl⟩,h⟩}}
change ((af.map (gc d.length)).filter (λc=>(a::d)[c.val] ∉ e)).card=_;rw[D,dh]}
{
simp only[y,h4,↓reduceIte,fk,hq,kb];rw[dJ (by simp),et];congr 1;have D:(af.map (gc d.length)).filter (λc=>(a::d)[c.val] ∉ e)=(af.filter λc:Fin d.length=>d[c.val] ∉ e).map (gc d.length):=by{
ext Q;simp only[ad,bX,aB,dl];constructor
{rintro⟨⟨c,rfl⟩,h⟩;exact⟨c,h,rfl⟩}
{rintro⟨c,h,rfl⟩;exact⟨⟨c,rfl⟩,h⟩}}
change ((af.map (gc d.length)).filter (λc=>(a::d)[c.val] ∉ e)).card=_;rw[D,dh]}}
rw[ab,E]}}
have ar:r-U K e<=i.card:=by{
let o:Set (u K r ⧸ e):=(λc=>e.mkQ (d.get c)) ''(i:Set (Fin d.length));have ah:cp K o=⊤:=by{
rw[eV];intro W _;obtain⟨v,rfl⟩:=Submodule.mkQ_surjective e W;have S:v∈cp K (gS λc:{c:Fin d.length // c ∉ I}=>d.get c.1):=by rw[M];trivial
induction S using dU with
| mem ak j=>{
rcases j with⟨⟨c,h⟩,rfl⟩
by_cases L:d.get c∈e
{have:e.mkQ (d.get c)=0:=(Submodule.Quotient.mk_eq_zero e).mpr L;rw[this];exact ap _}
{exact cl ⟨c,ad.mpr ⟨kF.mpr ⟨aB c,h⟩,L⟩,rfl⟩}}
| zero=>rw[bH];exact ap _
| add _ _ _ _ j F=>rw[bY];exact aE _ (j trivial) (F trivial)
| smul a _ _ j=>rw[c5];exact ay _ _ (j trivial)}
have al:U K (u K r ⧸ e)<=i.card:=by{
calc U K (u K r ⧸ e)
_=U K (cp K o):=by rw[ah,bF]
_<=(i.image (λc=>e.mkQ (d.get c))).card:=by{
have T:(i.image (λc=>e.mkQ (d.get c)):Set (u K r ⧸ e))=o:=by ext ak;simp[o]
rw[<-T];exact finrank_span_finset_le_card _}
_<=i.card:=Finset.card_image_le}
have am:U K (u K r ⧸ e)=r-U K e:=by have:=Submodule.finrank_quotient_add_finrank e;rw[a5] at this;omega
omega}
let n:=I.filter λc=>d.get c∈e;have ao:n.card+k.card=x:=by rw[<-H];exact Finset.card_filter_add_card_filter_not (λc=>d.get c∈e)
have P:x+(r-U K e)-z d e<=n.card:=by omega
have Y:(∏c∈n,V (d.get c))∈dm e^n.card:=by{
suffices∀A:an (Fin d.length),(∀c∈A,d.get c∈e)->(∏c∈A,V (d.get c))∈dm e^A.card from
 this n (λc h=>(ad.mp h).2)
intro A;induction A using b3 with
| empty=>intro _;simp
| insert a o y E=>{
intro J;rw[ep y,dJ y,pow_succ'];exact h0 (fp ⟨d.get a,J a (cD a o),rfl⟩) (E (λc h=>J c (ew h)))}}
have ag:(∏c∈I,V (d.get c))=(∏c∈k,V (d.get c))*(∏c∈n,V (d.get c)):=by rw[bz,<-Finset.prod_filter_mul_prod_filter_not I (λc=>d.get c∈e)]
rw[ag];exact bh _ _ (bd e P Y)}
section
variable {K:Type*} [aa K]
lemma j4 {r s:ℕ} (h:u K r→ₗ[K] u K s) (A:gC h) (d:ae (u K r)) (n:ℕ) {f:ac (Fin r) K} (y:f∈cQ d n):aF h f∈cQ (d.map h) n:=by{
refine dU ?_ (by simp) (λ_ _ _ _ c i=>by rw[bY];exact aE _ c i) (λa _ _ c=>by rw[c5];exact ay _ _ c) y;rintro _ ⟨I,o,z,rfl⟩;have k:(d.map h).length=d.length:=h6 h;let j:an (Fin (d.map h).length):=I.map (finCongr k).symm.toEmbedding;refine cl ⟨j,by simp[j,o],?_,?_⟩
{
rw[eV];intro w _;obtain⟨v,rfl⟩:=A w;have D:v∈cp K (gS λe:{e:Fin d.length // e ∉ I}=>d.get e.1):=by rw[z];trivial
induction D using dU with
| mem E c=>{
rcases c with⟨⟨e,x⟩,rfl⟩
refine cl ⟨⟨(finCongr k).symm e,by simp[j,x]⟩,?_⟩;simp[fk]}
| zero=>rw[bH];exact ap _
| add _ _ _ _ c i=>rw[bY];exact aE _ (c trivial) (i trivial)
| smul a _ _ c=>rw[c5];exact ay _ _ (c trivial)}
{rw[eM,fI];refine dZ rfl λe _=>?_;rw[eS];simp[fk]}}
lemma l0 {r:ℕ} (c:ae (u K r)) (n:ℕ) (j:Fin r) {f:ac (Fin r) K} (y:f∈cQ c n):aA j f∈cQ c (n-1):=by{
refine dU ?_ (by simp) (λ_ _ _ _ hx hy=>by rw[bY];exact aE _ hx hy) (λa _ _ hx=>by rw[dt,ig,<-dt];exact ay _ _ hx) y;rintro _ ⟨I,G,o,rfl⟩
classical
have x:∀(h:an (Fin c.length)),aA j (∏e∈h,V (c.get e))=∑d∈h,C (c.get d j)*∏e∈h.erase d,V (c.get e):=by{
intro h;induction h using b3 with
| empty=>simp
| insert a h i A=>{
rw[ep i,eW,hd,A,ce i];simp only[dX i,bt];congr 1;refine aH rfl λd k=>?_;have E:d≠a:=λz=>i (z ▸ k);rw[hJ E.symm,ep (by simp[i])];ring}}
rw[x I];refine bq _ λd k=>?_;change (algebraMap K (ac (Fin r) K)) (c.get d j)*∏e∈I.erase d,V (c.get e)∈cQ c (n-1);rw[<-bs];refine ay _ _ (cl ⟨I.erase d,?_,?_,rfl⟩)
{rw[cS k,G]}
{rw[eV];refine bM (dP o.symm) (ke ?_);rintro _ ⟨⟨e,D⟩,rfl⟩;exact⟨⟨e,λF=>D (dV F)⟩,rfl⟩}}
lemma lN {r:ℕ} (v:u K r) (c:ae (u K r)) (d:ℕ) {h:ac (Fin r) K} (o:h∈cQ c d):V v*h∈cQ (v::c) (d+1):=by{
refine dU ?_ (by simp) (λ_ _ _ _ hx hy=>by rw[eC];exact aE _ hx hy) (λa _ _ hx=>by rw[bs,jn,<-bs];exact ay _ _ hx) o;rintro _ ⟨I,i,n,rfl⟩;let e:an (Fin (v::c).length):=insert 0 (I.map (gc c.length));refine cl ⟨e,?_,?_,?_⟩
{rw[dJ (by simp),dh,i]}
{rw[eV];refine bM (dP n.symm) (ke ?_);rintro _ ⟨⟨j,k⟩,rfl⟩;refine⟨⟨j.succ,by simp[e,k]⟩,?_⟩;simp[fk]}
{rw[ep (by simp),fI];rfl}}
lemma mC {r:ℕ} {E A:ae (u K r)} (F:E.Perm A) (k:ℕ):cQ E k=cQ A k:=by{
have z:∀{e h:ae (u K r)} (d:Fin e.length ≃ Fin h.length),(∀c,h.get (d c)=e.get c)->cQ e k<=cQ h k:=by{
intro e h d i;refine eR.mpr ?_;rintro _ ⟨I,S,H,rfl⟩;refine cl ⟨I.map d.toEmbedding,by simp[S],?_,?_⟩
{rw[eV];refine bM (dP H.symm) (ke ?_);rintro _ ⟨⟨c,G⟩,rfl⟩;exact⟨⟨d c,by simp[G]⟩,i c⟩}
{rw[fI];refine dZ rfl λc _=>?_;exact au V (i c).symm}}
suffices∀{e h:ae (u K r)},e.Perm h->∃d:Fin e.length ≃ Fin h.length,∀c,h.get (d c)=e.get c by{obtain⟨d,i⟩:=this F;exact dk (z d i) (z d.symm (λc=>by simpa using (i (d.symm c)).symm))}
intro e h L
induction L with
| nil=>exact⟨Equiv.refl _,λc=>fO c⟩
| @cons a l1 l2 _ ih=>{
obtain⟨d,i⟩:=ih;let f:Fin (a::l1).length->Fin (a::l2).length:=dc 0 (λc=>(d c).succ);let o:Fin (a::l2).length->Fin (a::l1).length:=dc 0 (λc=>(d.symm c).succ);refine⟨⟨f,o,?_,?_⟩,?_⟩
{intro c;refine dc rfl (λx=>by simp[f,o]) c}
{intro c;refine dc rfl (λx=>by simp[f,o]) c}
{intro c;refine dc rfl (λx=>by simpa[f] using i x) c}}
| swap a b j=>{
let d:Fin (b::a::j).length ≃ Fin (a::b::j).length:=nY ⟨0,by simp⟩ ⟨1,by simp⟩;refine⟨d,λc=>?_⟩;refine dc ?_ (λJ=>dc ?_ (λn=>?_) J) c
{simp[d,Equiv.swap_apply_left]}
{simp[d,Equiv.swap_apply_right]}
{
have M:n.succ.succ≠(⟨0,by simp⟩:Fin (b::a::j).length):=by intro y;have:=au Fin.val y;simp at this
have Q:n.succ.succ≠(⟨1,by simp⟩:Fin (b::a::j).length):=by intro y;have:=au Fin.val y;simp at this
change (a::b::j).get (nY ⟨0,by simp⟩ ⟨1,by simp⟩ n.succ.succ)=(b::a::j).get n.succ.succ;rw[Equiv.swap_apply_of_ne_of_ne M Q];rfl}}
| trans _ _ O N=>{
obtain⟨D,U⟩:=O;obtain⟨T,P⟩:=N;exact⟨D.trans T,λc=>(P (D c)).trans (U c)⟩}}
def S (r:ℕ):u K (r+1)→ₗ[K] u K r where
 toFun x i:=x i.castSucc
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def A (r:ℕ):u K r→ₗ[K] u K (r+1) where
 toFun x:=bv x 0
 map_add' x y:=by ext c;refine av ?_ ?_ c<;>simp
 map_smul' a x:=by ext c;refine av ?_ ?_ c<;>simp
lemma gJ (r:ℕ):S (K:=K) r (Z (o r) 1)=0:=by{ext c;simp[S]}
lemma ld (r:ℕ) (f:ac (Fin (r+1)) K) (N:aF (S (K:=K) r) f=0):∃H:ac (Fin (r+1)) K,f=X (o r)*H:=by{
let P:=f.support.filter λm=>m (o r)=0;have L:∀m∈P,coeff m f=0:=by{
intro m j;have y:m (o r)=0:=(ad.mp j).2;let u:Fin r→₀ℕ:=ax.symm (λd=>m d.castSucc);have k:=au (coeff u) N;rw[eL,show f=∑c∈f.support,monomial c (coeff c f) from ek f,bN,fQ] at k;have M:∀c∈f.support,coeff u (aF (S (K:=K) r) (monomial c (coeff c f)))=if c=m then coeff c f else 0:=by{
intro c _;rw[fd,aL,linSubst_C,jj,eM]
by_cases h:c (o r)=0
{
have E:(∏d∈c.support,aF (S (K:=K) r) (X d^c d))=monomial (ax.symm λd=>c d.castSucc) 1:=by{
rw[ko (fE c.support) (λd _ hi=>by rw[jS.mp hi,ej,bV])];rw[mM,h,ej,bV,ci,fd,bV,bK,hC _ (fE _) _ (λ_ _=>ej _)];refine dZ rfl λd _=>?_;rw[de,linSubst_X];have F:S (K:=K) r (Z d.castSucc 1)=Z d 1:=by ext i;simp[S,dr,b9]
rw[F,ec];simp}
rw[E,k5,ci,dj];have G:ax.symm (λd:Fin r=>c d.castSucc)=u ↔ c=m:=by{
constructor
{
intro e;ext i;refine av ?_ ?_ i
{rw[h,y]}
{intro d;exact au (λz:Fin r→₀ℕ=>z d) e}}
{intro e;subst e;rfl}}
simp[G]}
{
have A:o r∈c.support:=j2.mpr h;have O:aF (S (K:=K) r) (X (o r)^c (o r))=0:=by rw[de,linSubst_X,gJ,i5,zero_pow h]
rw[g6 A O,ag,eL];have J:c≠m:=λe=>h (e ▸ y);simp[J]}}
rw[aH rfl M,mY] at k;simpa[(ad.mp j).1] using k}
refine⟨∑m∈f.support,if m (o r)=0 then 0 else monomial (m-bn (o r) 1) (coeff m f),?_⟩;rw[bt]
conv_lhs=>rw[ek f]
refine aH rfl λm j=>?_
by_cases n:m (o r)=0
{simp[n,L m (ad.mpr ⟨j,n⟩)]}
{
simp only[n,↓reduceIte];rw[X,monomial_mul,bK];have D:bn (o r) 1+(m-bn (o r) 1)=m:=by{
ext i;by_cases x:i=o r
{subst x;simp;omega}
{rw[dq,f1,cs x];simp}}
rw[D]}}
end
lemma lk {K:Type*} [bb K] {r:ℕ} (aA:ae (u K r)) (cu:∀v∈aA,v≠0) (aT:ℕ) (f:ac (Fin r) K) (cF:f.IsHomogeneous aT):f∈cQ aA aT ↔
 ∀c:aj K (u K r),U K c+1=r->aq c (aT+1-z aA c) f:=by{
constructor
{intro cb c a3;have:=bx aA aT c cb;rwa[show r-U K c=1 by omega] at this}
{
intro dh;suffices∀(ak:ℕ) {aH:ℕ} (Y:ae (u K aH)),Y.length=ak->(∀v∈Y,v≠0)->∀(A:ℕ) (G:ac (Fin aH) K),G.IsHomogeneous A->(∀c:aj K (u K aH),U K c+1=aH->aq c (A+1-z Y c) G)->G∈cQ Y A from
 this aA.length aA rfl cu aT f cF dh
intro ak;induction ak using j8 with
| h ak bV=>{
intro aH Y bQ bK A G bi bG
cases aH with
| zero=>{
cases A with
| zero=>{
have cr:G=C (coeff 0 G):=by{
conv_lhs=>rw[ek G]
rw[cw 0]
{simp}
{intro m ah bg;exact(bg (Subsingleton.elim m 0)).elim}
{intro aS;simp[fG.mp aS]}}
rw[cr];have n:(1:ac (Fin 0) K)∈cQ Y 0:=by refine cl ⟨∅,rfl,Subsingleton.elim _ _,by simp⟩
simpa[bs] using ay (cQ Y 0) (coeff 0 G) n}
| succ A=>{
have cL:G=0:=by{
conv_lhs=>rw[ek G]
refine bo λm ah=>?_;have:=bi (ar.mp ah);have di:m=0:=Subsingleton.elim m 0;rw[di] at this;simp at this}
rw[cL];exact ap _}}
| succ d=>{
cases Y with
| nil=>{
let c:aj K (u K (d+1)):=cg (gL (o d));have aZ:U K c+1=d+1:=by have n:=eu (gL (R:=K) (φ:=λ_:Fin (d+1)=>K) (o d));have cS:e7 (gL (R:=K) (φ:=λ_:Fin (d+1)=>K) (o d))=⊤:=gw.mpr λa=>⟨Z (o d) a,by simp⟩;rw[cS,bF,iS,a5,et] at n;exact n
have bR:=bG c aZ;simp only[bS,hr] at bR;rw[io bi bR (by omega)];exact ap _}
| cons v az=>{
have bw:v≠0:=bK v (kB ..);let a0:=cp K ({v}:Set (u K (d+1)))
classical
obtain⟨k,a2⟩:=g1 a0;have cO:U K k=d:=by have n:U K a0=1:=gy bw;have cZ:=df a0 k;rw[a2.sup_eq_top,a2.inf_eq_bot,bF,eA,a5,n] at cZ;omega
let aJ:dF (Fin d) K k:=(h5 K k).reindex (iA (by simp[cO]));let bk:Fin (d+1)->u K (d+1):=bv (λD=>(aJ D:u K (d+1))) v;have dm:LinearIndependent K bk:=by{
rw[eD];intro y aU;rw[bO] at aU;simp only[bk,d9,gM] at aU;have c1:(∑D:Fin d,y D.castSucc•(aJ D:u K (d+1)))∈k:=bq _ λD _=>ay _ _ (aJ D).2;have cC:y (o d)•v∈a0:=ay _ _ (cl (hc v));have bC:y (o d)•v=0:=by{
have:y (o d)•v∈k:=by rw[gZ aU];exact bP _ c1
exact(eG K).mp (a2.inf_eq_bot ▸ ⟨cC,this⟩)}
have ck:y (o d)=0:=(smul_eq_zero.mp bC).resolve_right bw;have c6:∑D:Fin d,y D.castSucc•aJ D=0:=Subtype.ext (by simpa[bC] using aU);have b9:=eD.mp aJ.linearIndependent _ c6;intro D;refine av ck b9 D}
let b:=hA dm (by simp);let e:u K (d+1)≃ₗ[K] u K (d+1):=b.equivFun;have ab:e v=Z (o d) 1:=by{
have:v=b (o d):=by simp[b,bk]
rw[this];ext j;change b.equivFun (b (o d)) j=_;rw[dF.equivFun_self b (o d) j];simp[dr,gU]}
let i:=az.map (q e);let J:=aF (q e) G;have bN:∀w∈i,w≠0:=by intro w ag aS;obtain⟨N,a6,rfl⟩:=ba.mp ag;exact bK N (kk v a6) (e.injective (by simpa using aS))
have bj:J.IsHomogeneous A:=hG (q e) bi;have bD:∀c:aj K (u K (d+1)),U K c+1=d+1->aq c (A+1-z (e v::i) c) J:=by{
intro c a3;let W:=c.comap (q e);have bz:W.map (q e)=c:=iq e.surjective c;have b2:U K W+1=d+1:=by have:U K W=U K c:=(cW e W).symm.trans (by rw[bz]);omega
have aK:z (e v::i) c=z (v::az) W:=by{
have de:∀(k:ae (u K (d+1))),z (k.map (q e)) c=z k W:=by{
intro k;induction k with
| nil=>simp[bS]
| cons a k aC=>rw[a9,aI,aI,aC];rfl}
simpa[i] using de (v::az)}
rw[aK,<-bz];exact b6 (q e) W _ (bG W b2)}
suffices hf1:J∈cQ (e v::i) A by{
have db:=j4 (q e.symm) e.symm.surjective (e v::i) A hf1;rw[show G=aF (q e.symm) J from (gq e G).symm];have c2:(e v::i).map (q e.symm)=v::az:=by simp[i,b1,cK]
rwa[c2] at db}
let π:=S (K:=K) d;let aP:=aF π J;let E:=(i.map π).filter (λw=>decide (w≠0));have bZ:E.length<ak:=by{
calc E.length<=(i.map π).length:=List.length_filter_le _ _
_=az.length:=by simp[i]
_<(v::az).length:=by simp
_=ak:=bQ}
have bW:∀w∈E,w≠0:=λw ag=>by simpa using (co.mp ag).2
have bL:aP.IsHomogeneous A:=hG π bj;have cm:∀x:aj K (u K d),U K x+1=d->aq x (A+1-z E x) aP:=by{
intro x du;let c:=x.comap π;have bc:gC π:=λH=>⟨bv H 0,by ext D;simp[π,S]⟩;have bU:c.map π=x:=iq bc x;have aZ:U K c+1=d+1:=by{
have n:=eu (π.domRestrict c);have cT:U K (cg π)=1:=by have ai:=eu π;rw[gw.mpr bc,bF,a5,a5] at ai;omega
have b7:cg π<=c:=λw ag=>by change π w∈x;rw[fo.mp ag];exact ap x
have dn:e7 (π.domRestrict c)=x:=by{ext H;simp only[hV,iv,Subtype.exists];exact⟨λ⟨M,ad,aL⟩=>aL ▸ ad,λa1=>by obtain⟨M,rfl⟩:=bc H;exact⟨M,a1,rfl⟩⟩}
have cJ:U K (cg (π.domRestrict c))=U K (cg π):=by{
have a4:cg (π.domRestrict c)≃ₗ[K] cg π:={
toFun:=λM=>⟨M.1.1,M.2⟩
invFun:=λH=>⟨⟨H.1,b7 H.2⟩,H.2⟩
map_add':=λ_ _=>rfl
map_smul':=λ_ _=>rfl
left_inv:=λ_=>rfl
right_inv:=λ_=>rfl}
exact a4.finrank_eq}
rw[dn,cJ,cT] at n;omega}
have cq:e v∈c:=by change π (e v)∈x;rw[ab,gJ];exact ap x
have cE:z E x=z (e v::i) c:=by{
have c8:z E x=z i c:=by{
change z ((i.map π).filter (λw=>decide (w≠0))) x=z i c;clear bU aZ bL bZ bW bN
induction i with
| nil=>simp[bS]
| cons a k aC=>{
rw[a9,br,aI]
by_cases a7:π a=0
{
have b4:a∈c:=by change π a∈x;rw[a7];exact ap x
simp only[a7,ne_eq,f4,c3,cx,↓reduceIte,aw b4,aQ,aC]}
{simp only[a7,ne_eq,h4,dO,↓reduceIte,aI,aC];rfl}}}
rw[aI,aw cq,aQ];exact c8}
rw[cE,<-bU];exact b6 π c _ (bD c aZ)}
have cB:aP∈cQ E A:=bV E.length bZ E rfl bW A aP bL cm;have cG:∃y∈cQ (e v::i) A,aF π y=aP:=by{
refine dU ?_ ⟨0,ap _,bH _⟩ ?_ ?_ cB
{
rintro _ ⟨I,cn,ce,rfl⟩;have ca:∃Q:Fin E.length ↪ Fin i.length,∀j:Fin E.length,π (i.get (Q j))=E.get j:=by{
have bu:∀(k:ae (u K (d+1))),∃Q:Fin ((k.map π).filter (λw=>decide (w≠0))).length ↪ Fin k.length,∀j,π (k.get (Q j))=((k.map π).filter (λw=>decide (w≠0))).get j:=by{
intro k;induction k with
| nil=>exact⟨⟨fO,λa=>fO a⟩,λa=>fO a⟩
| cons a k aC=>{
obtain⟨ax,bE⟩:=aC
by_cases bA:π a=0
{
have af:((a::k).map π).filter (λw=>decide (w≠0))=(k.map π).filter (λw=>decide (w≠0)):=by simp[bA]
exact⟨⟨λj=>(ax (j.cast (au gO af))).succ,λM H aL=>by{have:=ax.injective (iZ _ aL);exact Fin.ext (by simpa using au Fin.val this)}⟩,
 λj=>by{
have cP:=bE (j.cast (au gO af));have b0:((k.map π).filter (λw=>decide (w≠0))).get (j.cast (au gO af))=(((a::k).map π).filter (λw=>decide (w≠0))).get j:=by{
have cM:∀{l1 l2:ae (u K d)} (hl:l1=l2) (O:Fin l2.length),l1.get (O.cast (au gO hl.symm))=l2.get O:=by rintro _ _ rfl O;rfl
exact cM af.symm j}
exact cP.trans b0}⟩}
{
have af:((a::k).map π).filter (λw=>decide (w≠0))=π a::(k.map π).filter (λw=>decide (w≠0)):=by simp[bA]
let T:Fin (((a::k).map π).filter (λw=>decide (w≠0))).length ≃
 Fin (π a::(k.map π).filter (λw=>decide (w≠0))).length:=
 finCongr (au gO af)
refine⟨⟨λj=>dc 0 (λF=>(ax F).succ) (T j),?_⟩,?_⟩
{
intro M H aL;have cv:T M=T H:=by{
have bu:∀aV aM:Fin (((k.map π).filter (λw=>decide (w≠0))).length+1),dc (motive:=λ_=>Fin (k.length+1)) 0 (λF=>(ax F).succ) aV=dc (motive:=λ_=>Fin (k.length+1)) 0 (λF=>(ax F).succ) aM->aV=aM:=by{
intro aV aM am;revert am;refine dc ?_ ?_ aV
{refine dc (λ_=>rfl) (λF am=>?_) aM;exact absurd am.symm (nw _)}
{
intro be;refine dc (λam=>?_) (λF am=>?_) aM
{exact absurd am (nw _)}
{exact au Fin.succ (ax.injective (iZ _ am))}}}
exact bu (T M) (T H) aL}
exact T.injective cv}
{intro j;have bt:∀O:Fin (π a::(k.map π).filter (λw=>decide (w≠0))).length,π ((a::k).get (dc 0 (λF=>(ax F).succ) O))=(π a::(k.map π).filter (λw=>decide (w≠0))).get O:=λO=>dc rfl (λF=>bE F) O;simpa only[fk,Function.Embedding.coeFn_mk,T,finCongr_apply,Fin.val_cast,af] using bt (T j)}}}}
exact bu i}
obtain⟨Q,bI⟩:=ca;let aD:an (Fin (e v::i).length):=(I.map Q).map (gc i.length);refine⟨∏j∈aD,V ((e v::i).get j),cl ⟨aD,by simp[aD,cn],?_,rfl⟩,?_⟩
{
rw[eV];intro w _;let dt:=cp K ({e v}:Set (u K (d+1)));have cf:e v∈cp K (gS λj:{j:Fin (e v::i).length // j ∉ aD}=>(e v::i).get j.1):=cl ⟨⟨0,by simp[aD]⟩,rfl⟩;have bT:π w∈cp K (gS λj:{j:Fin E.length // j ∉ I}=>E.get j.1):=by rw[ce];trivial
have ct:∃N∈cp K (gS λj:{j:Fin (e v::i).length // j ∉ aD}=>(e v::i).get j.1),π N=π w:=by{
generalize π w=H at bT ⊢
induction bT using dU with
| mem M ad=>{
rcases ad with⟨⟨j,bt⟩,rfl⟩
refine⟨i.get (Q j),cl ⟨⟨(Q j).succ,?_⟩,rfl⟩,bI j⟩;intro cc;obtain⟨O,ci,cD⟩:=bX.mp cc;obtain⟨F,cz,rfl⟩:=bX.mp ci;have a4:F=j:=Q.injective (iZ _ cD);exact bt (a4 ▸ cz)}
| zero=>exact⟨0,ap _,bH _⟩
| add _ _ _ _ ad a1=>{
obtain⟨bl,a8,n⟩:=ad;obtain⟨cy,c4,ai⟩:=a1;exact⟨bl+cy,aE _ a8 c4,by rw[bY,n,ai]⟩}
| smul a _ _ ad=>{
obtain⟨bl,a8,n⟩:=ad;exact⟨a•bl,ay _ _ a8,by rw[c5,n]⟩}}
obtain⟨N,a6,dj⟩:=ct;have cN:w-N∈cg π:=by rw[fo,fh,dj,bJ]
have cH:w-N=(w (o d)-N (o d))•e v:=by{
ext D;refine av ?_ ?_ D
{rw[ab];simp}
{intro be;have:=ao (fo.mp cN) be;rw[ab];simp[S,b8 (aO be)] at this ⊢;exact this}}
have cs:w=N+(w (o d)-N (o d))•e v:=by rw[<-cH];abel
rw[cs];exact aE _ a6 (ay _ _ cf)}
{rw[eM,fI,fI];refine dZ rfl λj _=>?_;rw[eS];exact au V (bI j)}}
{rintro _ _ _ _ ⟨bh,bm,n⟩ ⟨dg,da,ai⟩;exact⟨bh+dg,aE _ bm da,by rw[bY,n,ai]⟩}
{rintro a _ _ ⟨bh,bm,n⟩;exact⟨a•bh,ay _ _ bm,by rw[c5,n]⟩}}
obtain⟨y,aN,dk⟩:=cG;have dl:aF π (J-y)=0:=by rw[fh,dk,bJ]
obtain⟨P,aW⟩:=ld d (J-y) dl
cases A with
| zero=>{
have aY:(J-y).IsHomogeneous 0:=bj.sub (aR _ 0 aN);have cA:J-y=0:=by{
rw[aW] at aY ⊢;by_contra bg;obtain⟨m,ah⟩:=hF.mpr (support_eq_empty.not.mpr bg);have cX:=aY (ar.mp ah);have ds:1<=m (o d):=by{
by_contra c0;push Not at c0;have cY:m (o d)=0:=by omega
have b5:coeff m (X (o d)*P)=0:=by rw[gb];simp[cY]
exact(ar.mp ah) b5}
have dq:1<=m.sum (λ_ e=>e):=by rw[bp _ _ (λ_=>rfl)];exact bM (by omega:1<=m (o d)) (dA (λ_ _=>ch _) (aB (o d)))
have dp:m.sum (λ_ e=>e)=0:=by simpa[bf,fr] using cX
omega}
rw[jt.mp cA];exact aN}
| succ L=>{
have aY:(J-y).IsHomogeneous (L+1):=bj.sub (aR _ _ aN);have c9:P.IsHomogeneous L:=by{
intro m ah;have bB:bn (o d) 1+m∈(X (o d)*P).support:=by rw[ar,gb];simpa[fy] using ah
rw[<-aW] at bB;have n:=aY (ar.mp bB);have ag:e9 (1:Fin (d+1)->ℕ) (bn (o d) 1+m)=1+e9 1 m:=by rw[bY,mo];simp
rw[ag] at n;exact Nat.succ.inj (by simpa[et] using n)}
have dd:∀c:aj K (u K (d+1)),U K c+1=d+1->aq c (L+1-z i c) P:=by{
intro c a3;have c7:aq c (L+2-z (e v::i) c) (V (e v)*P):=by{
rw[ab,ec,<-aW];have n:aq c (L+1+1-z (e v::i) c) J:=by simpa[ab] using bD c a3
have ai:aq c (L+1+1-z (e v::i) c) y:=by have:=bx (e v::i) (L+1) c aN;rwa[show d+1-U K c=1 by omega] at this
rw[<-ab];exact gP c n ai}
have cI:e v≠0:=by rw[ab];intro aS;have cj:=ao aS (o d);simp at cj
have aG:=ly c cI c7
by_cases aX:e v∈c
{
simp only[aX,↓reduceIte] at aG;have aK:z (e v::i) c=z i c:=by rw[aI,aw aX,aQ]
rw[aK] at aG;exact bd c (by omega) aG}
{
simp only[aX,↓reduceIte] at aG;have aK:z (e v::i) c=z i c+1:=by rw[aI,al aX,et]
rw[aK] at aG;exact bd c (by omega) aG}}
have b3:i.length<ak:=by simp[i];rw[<-bQ];simp
have cU:P∈cQ i L:=bV i.length b3 i rfl bN L P c9 dd;have cd:X (o d)*P∈cQ (e v::i) (L+1):=by rw[<-ec (o d),<-ab];exact lN (e v) i L cU
rw[show J=y+X (o d)*P by rw[<-aW];abel];exact aE _ aN cd}}}}}}
abbrev W (K:Type*) [CommRing K] (r:ℕ):=Finset (Fin r)->MvPolynomial (Fin r) K
def ah (K:Type*) [aa K] {r:ℕ} (c:Fin r) (I:an (Fin r)):K:=(-1:K)^(I.filter (.<c)).card
section
variable {K:Type*} [aa K]
lemma g3 {r:ℕ} {c d:Fin r} {I:an (Fin r)} (h:c<d) (e:c ∉ I):ah K d (insert c I)=-ah K d I:=by{simp only[ah,hU,h,↓reduceIte];rw[dJ (by simp[e]),dH];ring}
lemma hQ {r:ℕ} {d c:Fin r} {I:an (Fin r)} (e:c<=d):ah K c (insert d I)=ah K c I:=by{simp[ah,hU,eY.mpr e]}
lemma hR {r:ℕ} {c d:Fin r} {I:an (Fin r)} (h:c<d) (i:c∈I):ah K d (I.erase c)=-ah K d I:=by{have e:=g3 (K:=K) h (ey c I);rw[eQ i] at e;rw[e,eX]}
lemma eF {r:ℕ} {d c:Fin r} {I:an (Fin r)} (h:c<=d):ah K c (I.erase d)=ah K c I:=by{
simp only[ah,Finset.filter_erase]
by_cases e:d∈I.filter (.<c)
{exfalso;exact eY.mpr h (ad.mp e).2}
{rw[Finset.erase_eq_of_notMem e]}}
lemma lD {r:ℕ} {d c:Fin r} (z:d≠c)
 {I:an (Fin r)} (x:d∈I) (y:c∈I):
 ah K d (I.erase d)*ah K c ((I.erase d).erase c)=-(ah K c (I.erase c)*ah K d ((I.erase c).erase d)):=by{
rcases lt_or_gt_of_ne z with u | o
{have j:ah K c ((I.erase d).erase c)=ah K c (I.erase d):=eF (dR c);have n:ah K c (I.erase d)=-ah K c I:=hR u x;have e:ah K d (I.erase d)=ah K d I:=eF (dR d);have h:ah K c (I.erase c)=ah K c I:=eF (dR c);have i:ah K d ((I.erase c).erase d)=ah K d (I.erase c):=eF (dR d);have k:ah K d (I.erase c)=ah K d I:=eF u.le;rw[j,n,e,h,i,k];ring}
{have j:ah K c ((I.erase d).erase c)=ah K c (I.erase d):=eF (dR c);have n:ah K c (I.erase d)=ah K c I:=eF o.le;have e:ah K d (I.erase d)=ah K d I:=eF (dR d);have h:ah K c (I.erase c)=ah K c I:=eF (dR c);have i:ah K d ((I.erase c).erase d)=ah K d (I.erase c):=eF (dR d);have k:ah K d (I.erase c)=-ah K d I:=hR o y;rw[j,n,e,h,i,k];ring}}
lemma ls {r:ℕ} {d c:Fin r} (i:d≠c)
 {I:an (Fin r)} (k:d ∉ I) (j:c ∉ I):
 ah K d (insert c I)*ah K c I=-(ah K c (insert d I)*ah K d I):=by{
rcases lt_or_gt_of_ne i with e | h
{rw[hQ e.le,g3 e k];ring}
{rw[g3 h j,hQ h.le];ring}}
def N {r:ℕ} (c:Fin r) (d:W K r):W K r:=λI=>if c∈I then C (ah K c (I.erase c))*d (I.erase c) else 0
def O {r:ℕ} (f:ac (Fin r) K) (c:W K r):W K r:=λI=>f*c I
def G {r:ℕ} (v:u K r) (d:W K r):W K r:=λI=>∑c:Fin r,C (v c)*N c d I
def M {r:ℕ} (d:W K r):W K r:=λI=>∑c:Fin r,N c (λe=>aA c (d e)) I
def bg {r:ℕ} (c:Fin r) (d:W K r):W K r:=λI=>if c∈I then 0 else C (ah K c I)*d (insert c I)
def bG {r:ℕ} (d:W K r):W K r:=λI=>∑c:Fin r,X c*bg c d I
lemma eJ {r:ℕ} (c:Fin r) (d e:W K r):N c (d+e)=N c d+N c e:=by{funext I;simp only[N,bj];split_ifs<;>ring}
lemma f7 {r:ℕ} (c:Fin r):N c (0:W K r)=0:=by funext I;simp[N]
lemma iH {r:ℕ} (c:Fin r) (f:ac (Fin r) K) (d:W K r):N c (O f d)=O f (N c d):=by{funext I;simp only[N,O];split_ifs<;>ring}
lemma gK {r:ℕ} (c:Fin r) (d:W K r):N c (N c d)=0:=by{
funext I;simp only[N,aM];split_ifs with h1 h2
{exact(ey c I h2).elim}
{ring}
{rfl}}
lemma hS {r:ℕ} (c d:Fin r) (o:W K r):N c (N d o)=-N d (N c o):=by{
by_cases i:c=d
{subst i;funext I;simp[gK]}
{
funext I;simp only[N,cz]
by_cases h:c∈I<;>by_cases e:d∈I
{have n:d∈I.erase c:=a2.mpr ⟨Ne.symm i,e⟩;have j:c∈I.erase d:=a2.mpr ⟨i,h⟩;simp only[h,e,n,j,↓reduceIte];have u:(I.erase d).erase c=(I.erase c).erase d:=Finset.erase_right_comm;rw[<-bk,<-bk,<-aL,<-aL,lD i h e,dS,il,u]}
{have n:d ∉ I.erase c:=λk=>e (dV k);simp[h,e,n]}
{have j:c ∉ I.erase d:=λk=>h (dV k);simp[h,e,j]}
{simp[h,e]}}}
lemma cG {r:ℕ} (v:u K r) (d c:W K r):G v (d+c)=G v d+G v c:=by{funext I;simp[G,eJ,eC,c6]}
lemma md {r:ℕ} (a:K) (v:u K r) (c:W K r):G (a•v) c=O (C a) (G v c):=by{funext I;simp[G,O,bt,bk]}
lemma d0 {r:ℕ} (d v:u K r) (c:W K r):G (d+v) c=G d c+G v c:=by{funext I;simp[G,gh,c6]}
lemma fl {r:ℕ} (c:W K r):G 0 c=0:=by funext I;simp[G]
lemma bl {r:ℕ} (v:u K r):G v 0=0:=by funext I;simp[G,f7]
lemma hT {r:ℕ} (v:u K r) (f:ac (Fin r) K) (c:W K r):G v (O f c)=O f (G v c):=by{funext I;simp only[G,O,iH,bt];refine aH rfl λi _=>by ring}
lemma e5 {r:ℕ} (h v:u K r) (e:W K r):G h (G v e)=-G v (G h e):=by{
funext I;have j:G h (G v e) I=∑c:Fin r,∑d:Fin r,C (h c*v d)*N c (N d e) I:=by{
simp only[G];refine aH rfl λc _=>?_;have i:N c (G v e) I=∑d:Fin r,C (v d)*N c (N d e) I:=by{
simp only[N,G];split_ifs
{simp[bt];refine aH rfl λd _=>by ring}
{simp}}
rw[i,bt];refine aH rfl λd _=>by rw[aL,bk]}
have k:G v (G h e) I=∑d:Fin r,∑c:Fin r,C (v d*h c)*N d (N c e) I:=by{
simp only[G];refine aH rfl λd _=>?_;have i:N d (G h e) I=∑c:Fin r,C (h c)*N d (N c e) I:=by{
simp only[N,G];split_ifs
{simp[bt];refine aH rfl λc _=>by ring}
{simp}}
rw[i,bt];refine aH rfl λc _=>by rw[aL,bk]}
rw[cz,j,k,dM,<-eE];refine aH rfl λc _=>?_;rw[<-eE];refine aH rfl λd _=>?_;rw[bz (h d) (v c),hS c d e,cz,gi,eX]}
lemma da {r:ℕ} (v:u K r) (c:W K r):G v (G v c)=0:=by{
funext I;have z:G v (G v c) I=∑e:Fin r,∑d:Fin r,C (v e*v d)*N e (N d c) I:=by{
simp only[G];refine aH rfl λe _=>?_;have x:N e (G v c) I=∑d:Fin r,C (v d)*N e (N d c) I:=by{
simp only[N,G];split_ifs
{simp[bt];refine aH rfl λd _=>by ring}
{simp}}
rw[x,bt];refine aH rfl λd _=>by rw[aL,bk]}
rw[z,aM];rw[show (∑e:Fin r,∑d:Fin r,C (v e*v d)*N e (N d c) I)=∑p∈(af:an (Fin r×Fin r)).filter (λp=>p.1<p.2),(C (v p.1*v p.2)*N p.1 (N p.2 c) I+C (v p.2*v p.1)*N p.2 (N p.1 c) I) by{
rw[<-mc,<-fv af (λp:Fin r×Fin r=>p.1=p.2)];have o:∑p∈af.filter (λp:Fin r×Fin r=>p.1=p.2),C (v p.1*v p.2)*N p.1 (N p.2 c) I=0:=bo λp h=>by rw[(ad.mp h).2,gK,aM,ag]
rw[o,aQ,<-fv (af.filter λp:Fin r×Fin r=>p.1≠p.2) (λp:Fin r×Fin r=>p.1<p.2),show (af.filter λp:Fin r×Fin r=>p.1≠p.2).filter (λp=>p.1<p.2)=af.filter (λp:Fin r×Fin r=>p.1<p.2) by{ext p;simp;exact λk=>ne_of_lt k}]
rw[c6];congr 1;refine cE (λp _=>(p.2,p.1)) (λp h=>by{have n:=(ad.mp (ad.mp h).1).2;have y:=(ad.mp h).2;exact ad.mpr ⟨aB _,f9 (eY.mp y) (Ne.symm n)⟩}) (λa _ b _ k=>by cases a;cases b;simp_all) (λi j=>⟨(i.2,i.1),ad.mpr
⟨ad.mpr ⟨aB _,ne_of_gt (ad.mp j).2⟩,eY.mpr (gT (ad.mp j).2)⟩,by cases i;rfl⟩) (λ_ _=>rfl)}]
refine bo λp _=>?_;rw[bz (v p.2) (v p.1),hS p.2 p.1 c,cz,gi,add_neg_cancel]}
lemma b2 {r:ℕ} (d c:W K r):M (d+c)=M d+M c:=by{funext I;simp[M,N,bY,eC,c6]}
lemma cA {r:ℕ} (d c:W K r):M (d-c)=M d-M c:=by{funext I;simp[M,N,fh,mul_sub,hP]}
lemma cc {r:ℕ} (c:W K r):M (-c)=-M c:=by{funext I;simp[M,N,dS,eE]}
lemma a7 {r:ℕ}:M (0:W K r)=0:=by funext I;simp[M,N]
lemma bU {r:ℕ} (a:K) (c:W K r):M (a•c)=a•M c:=by{funext I;simp only[M,N,bi,bs,bt];refine aH rfl λi _=>by split_ifs<;>simp[ig]<;>ring}
lemma fJ {r:ℕ} (f:ac (Fin r) K) (d:W K r):M (O f d)=(∑c:Fin r,N c (O (aA c f) d))+O f (M d):=by{
funext I;simp only[M,O,aJ,bj,N,eW,bt];rw[<-c6];refine aH rfl λc _=>?_
by_cases e:c∈I<;>simp[e]<;>ring}
lemma f8 {r:ℕ} (c:Fin r) (h:W K r):M (N c h)=-N c (M h):=by{
funext I;simp only[M,cz];have y:∀d:Fin r,N d (λj=>aA d (N c h j)) I=N d (N c (λj=>aA d (h j))) I:=by{
intro d;simp only[N]
by_cases n:d∈I<;>simp only[n,↓reduceIte]
by_cases i:c∈I.erase d<;>simp[i]}
simp_rw [y,hS _ c _,cz,eE];congr 1;simp only[N];split_ifs with i
{
rw[M,bt];refine aH rfl λx _=>?_
by_cases e:x=c
{subst e;simp[N]}
{
by_cases k:x∈I
{have u:x∈I.erase c:=a2.mpr ⟨e,k⟩;have o:c∈I.erase x:=a2.mpr ⟨Ne.symm e,i⟩;simp only[N,u,o,↓reduceIte]}
{simp[N,e,k]}}}
{simp}}
lemma cF {r:ℕ} (v:u K r) (d:W K r):M (G v d)=-G v (M d):=by{
funext I;have j:M (G v d) I=∑c:Fin r,C (v c)*M (N c d) I:=by{
simp only[M,G];have i:∀e:Fin r,N e (λh=>aA e (∑c:Fin r,C (v c)*N c d h)) I=∑c:Fin r,C (v c)*N e (λh=>aA e (N c d h)) I:=by{
intro e;simp only[N,bN,ig];split_ifs
{simp[bt];refine aH rfl λc _=>by ring}
{simp}}
simp_rw [i];rw[dM];refine aH rfl λc _=>by rw[bt]}
rw[j,cz,G,<-eE];refine aH rfl λc _=>by rw[f8 c d,cz,gi]}
lemma d4 {r:ℕ} (d:W K r):M (M d)=0:=by{
funext I;simp only[M,aM];have o:∑e:Fin r,N e (λy=>aA e (∑h:Fin r,N h (λc=>aA h (d c)) y)) I=∑e:Fin r,∑h:Fin r,N e (N h (λc=>aA e (aA h (d c)))) I:=by{
refine aH rfl λe _=>?_;simp only[N,bN];split_ifs
{
rw[bt];refine aH rfl λh _=>?_
by_cases x:h∈I.erase e<;>simp[x]}
{simp}}
rw[o];rw[show (∑e:Fin r,∑h:Fin r,N e (N h (λc=>aA e (aA h (d c)))) I)=∑p∈(af:an (Fin r×Fin r)).filter (λp=>p.1<p.2),(N p.1 (N p.2 (λc=>aA p.1 (aA p.2 (d c)))) I+N p.2 (N p.1 (λc=>aA p.2 (aA p.1 (d c)))) I) by{
rw[<-mc,<-fv af (λp:Fin r×Fin r=>p.1=p.2)];have z:∑p∈af.filter (λp:Fin r×Fin r=>p.1=p.2),N p.1 (N p.2 (λc=>aA p.1 (aA p.2 (d c)))) I=0:=bo λp i=>by rw[(ad.mp i).2,gK,aM]
rw[z,aQ,<-fv (af.filter λp:Fin r×Fin r=>p.1≠p.2) (λp:Fin r×Fin r=>p.1<p.2),show (af.filter λp:Fin r×Fin r=>p.1≠p.2).filter (λp=>p.1<p.2)=af.filter (λp:Fin r×Fin r=>p.1<p.2) by{ext p;simp;exact λk=>ne_of_lt k}]
rw[c6];congr 1;refine cE (λp _=>(p.2,p.1)) (λp i=>ad.mpr ⟨aB _,f9 (eY.mp (ad.mp i).2) (Ne.symm (ad.mp (ad.mp i).1).2)⟩) (λa _ b _ k=>by cases a;cases b;simp_all) (λj n=>⟨(j.2,j.1),ad.mpr
⟨ad.mpr ⟨aB _,ne_of_gt (ad.mp n).2⟩,eY.mpr (gT (ad.mp n).2)⟩,by cases j;rfl⟩) (λ_ _=>rfl)}]
refine bo λp _=>?_;have u:(λc=>aA p.2 (aA p.1 (d c)))=(λc=>aA p.1 (aA p.2 (d c))):=funext λc=>mA p.2 p.1 (d c);rw[u,hS p.2 p.1,cz,add_neg_cancel]}
def ca {r:ℕ} (d:ℕ) (c:W K r):Prop:=∀I:an (Fin r),I.card≠d->c I=0
def k4 {r:ℕ} (w:ℕ) (c:W K r):Prop:=∀I:an (Fin r),(c I).IsHomogeneous (w-I.card)/\(w<I.card->c I=0)
lemma lu {r:ℕ} (c d:Fin r) (o:W K r):N c (bg d o)+bg d (N c o)=if c=d then o else 0:=by{
funext I;simp only[bj,N,bg]
by_cases h:c=d
{
subst h;simp only[↓reduceIte]
by_cases e:c∈I
{
simp only[e,↓reduceIte,ey,aW];rw[eQ e,<-bk,<-aL];have k:ah K c (I.erase c)*ah K c (I.erase c)=1:=by simp[ah,<-cr,<-cJ,cI]
rw[k,bV,bK]}
{
simp only[e,↓reduceIte,cD,dX e,aQ];rw[<-bk,<-aL];have k:ah K c I*ah K c I=1:=by simp[ah,<-cr,<-cJ,cI]
rw[k,bV,bK]}}
{
simp only[h,↓reduceIte,aM]
by_cases e:c∈I<;>by_cases i:d∈I
{simp[e,i,a2.mpr ⟨Ne.symm h,i⟩]}
{
have u:d ∉ I.erase c:=λA=>i (dV A);have n:c∈insert d I:=ew e;simp only[e,i,u,n,↓reduceIte];rw[show (insert d I).erase c=insert d (I.erase c) from hJ (Ne.symm h),<-bk,<-bk,<-aL,<-aL];have D:=ls (K:=K) h (ey c I) u;rcases lt_or_gt_of_ne h with y | z
{have x:=hR (K:=K) y e;have j:=hQ (K:=K) (gT y) (I:=I.erase c);rw[j,x,gi,dS,il,bz (ah K d I)];exact neg_add_cancel _}
{have x:=eF (K:=K) (gT z) (I:=I);have j:=g3 (K:=K) z u;rw[x,j,gi,dS,il,bz (ah K d I)];exact add_neg_cancel _}}
{simp[e,i]}
{
have n:c ∉ insert d I:=by simp[h,e]
simp[e,i,n]}}}
lemma lE {r w:ℕ} (e:W K r) (y:k4 w e):M (bG e)+bG (M e)=(w:K)•e:=by{
funext I;simp only[bj,M,bG,bi,bs];have x:∑c:Fin r,N c (λi=>aA c (∑d:Fin r,X d*bg d e i)) I=(∑c:Fin r,N c (bg c e) I)+∑c:Fin r,∑d:Fin r,X d*N c (bg d (λh=>aA c (e h))) I:=by{
have k:∀c:Fin r,N c (λi=>aA c (∑d:Fin r,X d*bg d e i)) I=N c (bg c e) I+∑d:Fin r,X d*N c (bg d (λh=>aA c (e h))) I:=by{
intro c;have H:∀i,aA c (∑d:Fin r,X d*bg d e i)=bg c e i+∑d:Fin r,X d*bg d (λh=>aA c (e h)) i:=by{
intro i;simp only[bN,eW,ht];rw[c6];congr 1
{
rw[cw c]
{simp}
{intro d _ o;simp[o]}
{intro u;exact(u (aB c)).elim}}
{refine aH rfl λd _=>?_;congr 1;simp only[bg];split_ifs<;>simp}}
simp_rw [H];simp only[N];split_ifs
{rw[eC,bt];congr 1;refine aH rfl λd _=>by ring}
{simp}}
simp_rw [k,c6]}
have n:∑d:Fin r,X d*bg d (λi=>∑c:Fin r,N c (λh=>aA c (e h)) i) I=∑c:Fin r,∑d:Fin r,X d*bg d (N c (λh=>aA c (e h))) I:=by{
have k:∀d:Fin r,bg d (λi=>∑c:Fin r,N c (λh=>aA c (e h)) i) I=∑c:Fin r,bg d (N c (λh=>aA c (e h))) I:=by{
intro d;simp only[bg];split_ifs
{simp}
{simp[bt]}}
simp_rw [k,bt];exact dM}
have F:∑c:Fin r,X c*bg c (M e) I=∑c:Fin r,∑d:Fin r,X d*bg d (N c (λh=>aA c (e h))) I:=n;rw[x,F,jv,<-c6];have G:(∑c:Fin r,((∑d:Fin r,X d*N c (bg d (λh=>aA c (e h))) I)+∑d:Fin r,X d*bg d (N c (λh=>aA c (e h))) I))=∑c:Fin r,X c*aA c (e I):=by{
refine aH rfl λc _=>?_;rw[<-c6];have j:∀d:Fin r,X d*N c (bg d (λh=>aA c (e h))) I+X d*bg d (N c (λh=>aA c (e h))) I=if c=d then X d*aA c (e I) else 0:=by intro d;rw[<-eC];have z:=ao (lu c d (λh=>aA c (e h))) I;simp only[bj] at z;rw[z];split_ifs<;>simp
simp_rw [j];rw[cw c]
{simp}
{intro d _ o;simp[Ne.symm o]}
{intro u;exact(u (aB c)).elim}}
have E:∑c:Fin r,N c (bg c e) I=C (I.card:K)*e I:=by{
have j:∀c:Fin r,N c (bg c e) I=if c∈I then e I else 0:=by{
intro c;simp only[N,bg];split_ifs with x n
{exact(ey c I n).elim}
{
rw[eQ x,<-bk,<-aL];have D:ah K c (I.erase c)*ah K c (I.erase c)=1:=by simp[ah,<-cr,<-cJ,cI]
rw[D,bV,bK]}
{rfl}}
simp_rw [j];simp}
rw[G,E,mB (y I).1]
by_cases A:I.card<=w
{rw[<-gh,<-bY,<-Nat.cast_add,show I.card+(w-I.card)=w by omega];simp}
{push Not at A;rw[(y I).2 A];simp}}
end
def b7 (K:Type*) [aa K] (r:ℕ):W K r:=λI=>if I=∅ then 1 else 0
section
variable {K:Type*} [aa K]
lemma me {r:ℕ}:M (b7 K r)=0:=by{funext I;simp only[M,N,b7,aM];refine bo λi _=>?_;split_ifs<;>simp[ju]}
def bm {r:ℕ} (d:ae (u K r)) (c:W K r):W K r:=d.foldr G c
lemma l3 {r:ℕ} (c:ae (u K r)) (d:W K r):M (bm c d)=(-1:K)^c.length•bm c (M d):=by{
induction c with
| nil=>simp[bm]
| cons v c h=>{
change M (G v (bm c d))=_;rw[cF,h];simp only[bm,i8,ct,dH];funext I;simp only[cz,bi,G,bs,aL,de,dS,bV,bt,N];rw[<-eE];refine aH rfl λi _=>by by_cases e:i∈I<;>simp[e]<;>ring}}
def aV {r s:ℕ} (c:u K r→ₗ[K] u K s) (I:an (Fin r)):W K s:=bm ((I.sort (.<=·)).map λd=>c (Z d 1)) (b7 K s)
lemma mf {r s:ℕ} (e:u K r→ₗ[K] u K s) (I:an (Fin r)):M (aV e I)=0:=by{
have h:∀(c:ae (u K s)),bm c (0:W K s)=0:=by{
intro c;induction c with
| nil=>rfl
| cons v c d=>change G v (bm c 0)=0;rw[d,bl]}
rw[aV,l3,me,h,cb]}
lemma lv {r s:ℕ} (f:Fin r->u K s) (c:Fin r) (I:an (Fin r)) (o:c ∉ I) (h:W K s):G (f c) (bm ((I.sort (.<=·)).map f) h)=ah K c I•bm (((insert c I).sort (.<=·)).map f) h:=by{
have M:(insert c I).sort (.<=·)=(I.sort (.<=·)).orderedInsert (.<=·) c:=by{
have Q:((insert c I).sort (.<=·)).Pairwise (.<=·):=gA _ _;have O:((I.sort (.<=·)).orderedInsert (.<=·) c).Pairwise (.<=·):=(gA I (.<=·)).orderedInsert c;have D:((insert c I).sort (.<=·)).Perm ((I.sort (.<=·)).orderedInsert (.<=·) c):=by{
rw[jY (kw _ _) (by{
have j:(I.sort (.<=·)).Nodup:=kw _ _;have i:c ∉ I.sort (.<=·):=by simpa[gI] using o
exact((List.perm_orderedInsert (.<=·) c (I.sort (.<=·))).nodup_iff).mpr (List.nodup_cons.mpr ⟨i,j⟩)})]
intro e;simp[gI,List.mem_orderedInsert]}
exact D.eq_of_pairwise (λ_ _ _ _ h1 h2=>dk h1 h2) Q O}
rw[M];have E:∀(d:ae (Fin r)),c ∉ d->d.Pairwise (.<=·)->G (f c) (bm (d.map f) h)=(-1:K)^(d.filter (λe=>decide (e<c))).length•bm ((d.orderedInsert (.<=·) c).map f) h:=by{
intro d;induction d with
| nil=>intro _ _;simp[bm]
| cons a d F=>{
intro i y;have P:c≠a:=λV=>i (V ▸ kB ..);have z:c ∉ d:=λS=>i (kk a S);have Y:d.Pairwise (.<=·):=y.tail;rcases lt_or_gt_of_ne P with n | x
{
simp only[a9,nj,aw n.le,br,eY.mpr n.le,c3,cx,↓reduceIte];have H:(d.filter λe=>decide (e<c)).length=0:=by rw[ms,iI];intro e T;simp only[decide_eq_true_eq,eY];exact bM n.le ((List.pairwise_cons.mp y).1 e T)
rw[H,ej,bI];rfl}
{simp only[a9,nj,al (not_le.mpr x),br,x,dO,↓reduceIte,ct,dH];change G (f c) (G (f a) (bm (d.map f) h))=((-1:K)^(d.filter λe=>decide (e<c)).length*(-1))•G (f a) (bm ((d.orderedInsert (.<=·) c).map f) h);rw[e5 (f c) (f a),F z Y];funext J;simp only[cz,bi,G,bs,aL,de,dS,bV,bt,N];rw[<-eE];refine aH rfl λk _=>by by_cases L:k∈J<;>simp[L]<;>ring}}}
have A:c ∉ I.sort (.<=·):=by simpa[gI] using o
have:=E (I.sort (.<=·)) A (gA I (.<=·));have U:((I.sort (.<=·)).filter (λe=>decide (e<c))).length=(I.filter (.<c)).card:=by have j:((I.sort (.<=·)).filter (λe=>decide (e<c))).Nodup:=(kw I (.<=·)).filter _;rw[<-lY j];congr 1;ext e;simp[gI]
rw[U] at this;exact this}
lemma fH {r s:ℕ} (d:u K r→ₗ[K] u K s) (c:Fin r) (I:an (Fin r)) (h:c ∉ I):G (d (Z c 1)) (aV d I)=ah K c I•aV d (insert c I):=
 lv (λe=>d (Z e 1)) c I h (b7 K s)
def Q {r s:ℕ} (c:u K r→ₗ[K] u K s) (d:W K r):W K s:=∑I:an (Fin r),O (aF c (d I)) (aV c I)
lemma fM {r s:ℕ} (c:u K r→ₗ[K] u K s) (d e:W K r):Q c (d+e)=Q c d+Q c e:=by{funext J;simp[Q,O,bY,gh,c6]}
lemma cL {r s:ℕ} (c:u K r→ₗ[K] u K s):Q c (0:W K r)=0:=by funext J;simp[Q,O]
lemma mD {r s:ℕ} (c:u K r→ₗ[K] u K s) (a:K) (d:W K r):Q c (a•d)=a•Q c d:=by{funext J;simp[Q,O,c5,bs,bt,bk]}
lemma e6 {r s:ℕ} (c:u K r→ₗ[K] u K s) (f:ac (Fin r) K) (d:W K r):Q c (O f d)=O (aF c f) (Q c d):=by{funext J;simp only[Q,O,aJ,aL,bt];refine aH rfl λI _=>by ring}
lemma ev {r:ℕ} (c:Fin r) (d:W K r):N c d=G (Z c 1) d:=by{
funext I;simp only[G];rw[cw c]
{simp}
{intro i _ h;simp[b8 h]}
{intro e;exact(e (aB c)).elim}}
lemma cj {r s:ℕ} (d:u K r→ₗ[K] u K s) (i:W K r):M (Q d i)=Q d (M i):=by{
have U:∀(I:an (Fin r)) (f:ac (Fin r) K),M (O (aF d f) (aV d I))=∑c:Fin r,if c∈I then 0 else
 O (C (ah K c I)*aF d (aA c f)) (aV d (insert c I)):=by{
intro I f;rw[fJ,mf];have E:O (aF d f) (0:W K s)=0:=by funext J;simp[O]
rw[E,aW];have y:(∑e:Fin s,N e (O (aA e (aF d f)) (aV d I)))=∑c:Fin r,O (aF d (aA c f)) (G (d (Z c 1)) (aV d I)):=by{
funext J;simp only[aJ,N,O,G,lr];have o:∑e:Fin s,(if e∈J then C (ah K e (J.erase e))*((∑c:Fin r,C (d (Z c 1) e)*aF d (aA c f))*aV d I (J.erase e)) else 0)=∑e:Fin s,∑c:Fin r,aF d (aA c f)*(C (d (Z c 1) e)*N e (aV d I) J):=by{
refine aH rfl λe _=>?_;simp only[N];split_ifs
{simp[fK,bt];refine aH rfl λc _=>by ring}
{simp}}
rw[o,dM];refine aH rfl λc _=>by change _=_*(∑e:Fin s,_);rw[bt];refine aH rfl λe _=>by simp only[N]}
rw[y];refine aH rfl λc _=>?_
by_cases k:c∈I
{
simp only[k,↓reduceIte];have ak:G (d (Z c 1)) (aV d I)=0:=by{
have n:I=insert c (I.erase c):=(eQ k).symm
conv_lhs=>rw[n]
have D:=fH d c (I.erase c) (ey c I);have T:ah K c (I.erase c)*ah K c (I.erase c)=1:=by simp[ah,<-cr,<-cJ,cI]
have ai:aV d (insert c (I.erase c))=ah K c (I.erase c)•G (d (Z c 1)) (aV d (I.erase c)):=by have:=au (ah K c (I.erase c)•·) D;rw[bu,T,bI] at this;exact this.symm
rw[ai];funext J;simp only[aM,G,N];have Y:∀e:Fin s,(if e∈J then C (ah K e (J.erase e))*(ah K c (I.erase c)•G (d (Z c 1)) (aV d (I.erase c))) (J.erase e) else 0)=C (ah K c (I.erase c))*(if e∈J then C (ah K e (J.erase e))*G (d (Z c 1)) (aV d (I.erase c)) (J.erase e) else 0):=by intro e;by_cases x:e∈J<;>simp[x,bs]<;>ring
have F:∑e:Fin s,C (d (Z c 1) e)*(if e∈J then C (ah K e (J.erase e))*(ah K c (I.erase c)•G (d (Z c 1)) (aV d (I.erase c))) (J.erase e) else 0)=C (ah K c (I.erase c))*G (d (Z c 1)) (G (d (Z c 1)) (aV d (I.erase c))) J:=by simp_rw [Y];rw[G,bt];refine aH rfl λe _=>by by_cases x:e∈J<;>simp[x,N]<;>ring
rw[F,da,aM,ag]}
rw[ak];funext J;simp[O]}
{simp only[k,↓reduceIte,fH d c I k];funext J;simp only[O,bi,bs,<-ds];ring}}
have L:M (Q d i)=∑I:an (Fin r),M (O (aF d (i I)) (aV d I)):=by{
funext J;simp only[Q,M,aJ];have al:∀e:Fin s,N e (λj=>aA e (∑I:an (Fin r),O (aF d (i I)) (aV d I) j)) J=∑I:an (Fin r),N e (λj=>aA e (O (aF d (i I)) (aV d I) j)) J:=by{
intro e;simp only[N,bN];split_ifs
{rw[bt]}
{simp}}
simp_rw [al];exact dM}
rw[L];simp_rw [U];funext J;simp only[Q,M,aJ,O,bN]
conv_lhs=>rw[dM]
conv_rhs=>arg 2;ext I;rw[fK]
conv_rhs=>rw[dM]
refine aH rfl λc _=>?_;have o:∑h:an (Fin r),(if c∈h then 0 else O (C (ah K c h)*aF d (aA c (i h))) (aV d (insert c h))) J=∑h∈af.filter (λh:an (Fin r)=>c ∉ h),C (ah K c h)*aF d (aA c (i h))*aV d (insert c h) J:=by rw[kx];refine aH rfl λh _=>by split_ifs<;>simp[O]
have A:∑I:an (Fin r),aF d (N c (λj=>aA c (i j)) I)*aV d I J=∑I∈af.filter (λI:an (Fin r)=>c∈I),C (ah K c (I.erase c))*aF d (aA c (i (I.erase c)))*aV d I J:=by{rw[kx];refine aH rfl λI _=>by simp only[N];split_ifs<;>simp[aL]}
rw[o,A];refine cE (λh _=>insert c h) (λh _=>by simp) (λao ab ap am P=>by have V:c ∉ ao:=(ad.mp ab).2;have S:c ∉ ap:=(ad.mp am).2;have:=au (λH=>H.erase c) P;simpa[dX V,dX S] using this) (λI n=>⟨I.erase c,ad.mpr ⟨aB _,ey c I⟩,eQ (ad.mp n).2⟩) (λh z=>by simp[dX (ad.mp z).2])}
lemma kL {r:ℕ} (I:an (Fin r)):aV (LinearMap.id:u K r→ₗ[K] u K r) I=λd=>if d=I then 1 else 0:=by{
induction I using b3 with
| empty=>funext d;simp[aV,bm,b7]
| insert c I i x=>{
have h:=fH (LinearMap.id:u K r→ₗ[K] u K r) c I i;simp only[LinearMap.id_apply,x] at h;rw[<-ev] at h;have j:ah K c I*ah K c I=1:=by simp[ah,<-cr,<-cJ,cI]
funext d;have k:=ao h d;simp only[bi,bs,N] at k;have n:aV (LinearMap.id:u K r→ₗ[K] u K r) (insert c I) d=C (ah K c I)*(if c∈d then C (ah K c (d.erase c))*(if d.erase c=I then 1 else 0) else 0):=by have:=au (λo=>C (ah K c I)*o) k;change C (ah K c I)*_=C (ah K c I)*(C (ah K c I)*_) at this;rw[<-bk,<-aL,j,bV,bK] at this;exact this.symm
rw[n]
by_cases e:d=insert c I
{subst e;simp[dX i,<-aL,j]}
{
simp only[e,↓reduceIte];split_ifs with h1 h2
{exfalso;apply e;have:=eQ h1;rw[h2] at this;exact this.symm}
{ring}
{ring}}}}
lemma nb {r:ℕ} (c:W K r):Q (LinearMap.id:u K r→ₗ[K] u K r) c=c:=by{
funext J;simp only[Q,jb,nr,kL,aJ,O];rw[cw J]
{simp}
{intro I _ e;simp[Ne.symm e]}
{intro d;exact(d (aB J)).elim}}
def Y {r:ℕ} (j:ae (u K r)) (w h:ℕ):
 aj K (W K r) where
 carrier:={i | ca h i/\(∀I,i I∈cQ j (w-h))/\(w<h->i=0)}
 add_mem':=λ{a b} ha hb=>⟨λI e=>by simp[ha.1 I e,hb.1 I e],
 λI=>aE _ (ha.2.1 I) (hb.2.1 I),
 λd=>by simp[ha.2.2 d,hb.2.2 d]⟩
 zero_mem':=⟨λ_ _=>rfl,λ_=>ap _,λ_=>rfl⟩
 smul_mem':=λc {a} ha=>⟨λI e=>by simp[ha.1 I e],
 λI=>ay _ c (ha.2.1 I),
 λd=>by simp[ha.2.2 d]⟩
lemma mg {r:ℕ} {h:ae (u K r)} {w e:ℕ}
 {i:W K r} (d:i∈Y h w e):k4 w i:=by{
intro I;constructor
{
by_cases c:I.card=e
{subst c;exact aR h (w-I.card) (d.2.1 I)}
{rw[d.1 I c];exact a1 _ _ _}}
{
intro j
by_cases c:I.card=e
{subst c;rw[d.2.2 j];rfl}
{exact d.1 I c}}}
lemma c0 {r:ℕ} {k:ae (u K r)} {w c:ℕ}
 {d:W K r} (j:d∈Y k w c):M d∈Y k w (c+1):=by{
refine⟨?_,?_,?_⟩
{
intro I J;simp only[M,N];refine bo λi _=>?_;split_ifs with hi
{
have:(I.erase i).card≠c:=by{have D:=cS hi;have Q:1<=I.card:=eb.mpr ⟨i,hi⟩;omega}
rw[j.1 _ this,bH,ag]}
{rfl}}
{
intro I;simp only[M,N];refine bq _ λi _=>?_;split_ifs
{
have o:=l0 k (w-c) i (j.2.1 (I.erase i))
by_cases P:w<=c
{
have A:w-c=0:=by omega
rw[A] at o;have E:aA i (d (I.erase i))=0:=by{
have n:=aR k 0 (A ▸ j.2.1 (I.erase i));have L:=gu i n;rw[show d (I.erase i)=C (coeff 0 (d (I.erase i))) from by{
conv_lhs=>rw[ek (d (I.erase i))]
rw[cw 0]
{simp}
{intro m y x;exfalso;apply x;have e:e9 (1:Fin r->ℕ) m=0:=n (ar.mp y);rw[bf,bp _ _ (λ_=>by simp)] at e;ext h;have H:=j7.mp e h (aB h);simpa using H}
{intro z;simp[fG.mp z]}}]
exact hs}
rw[E,ag];exact ap _}
{rw[show w-c-1=w-(c+1) by omega] at o;rw[<-dt];exact ay _ _ o}}
{exact ap _}}
{
intro O
by_cases D:w<c
{rw[j.2.2 D,a7]}
{
have G:w=c:=by omega
subst G;funext I;simp only[M,N,aM];refine bo λi _=>?_;split_ifs
{
have n:=aR k 0 (by simpa using j.2.1 (I.erase i));have F:d (I.erase i)=C (coeff 0 (d (I.erase i))):=by{
conv_lhs=>rw[ek (d (I.erase i))]
rw[cw 0]
{simp}
{intro m y x;exfalso;apply x;have e:e9 (1:Fin r->ℕ) m=0:=n (ar.mp y);rw[bf,bp _ _ (λ_=>by simp)] at e;ext h;simpa using j7.mp e h (aB h)}
{intro z;simp[fG.mp z]}}
rw[F,hs,ag]}
{rfl}}}}
def aS {r:ℕ} (h:ae (u K r)) (w d:ℕ) (c:W K r):Prop:=if d=0 then c=0 else∃e∈Y h w (d-1),M e=c
def HasCohom {r:ℕ} (e:ae (u K r)) (w d:ℕ):Prop:=∃c∈Y e w d,M c=0/\¬aS e w d c
lemma cT {r s:ℕ} (c:u K r→ₗ[K] u K s) (d e:W K r):Q c (d-e)=Q c d-Q c e:=by{funext J;simp[Q,O,fh,sub_mul,hP]}
lemma kZ {r:ℕ} {d e:ae (u K r)} (h:d.Perm e) (w c:ℕ):Y d w c=Y e w c:=by ext i;simp[Y,mC h]
end
lemma bL {K:Type*} [bb K] {r:ℕ} (h:ae (u K r)) (x:∀v∈h,v≠0) (w c:ℕ) (d:W K r):d∈Y h w c ↔
 ca c d/\(w<c->d=0)/\(∀I,I.card=c->(d I).IsHomogeneous (w-c)/\∀e:aj K (u K r),U K e+1=r->aq e (w-c+1-z h e) (d I)):=by{
constructor
{intro i;refine⟨i.1,i.2.2,λI E=>⟨aR h (w-c) (i.2.1 I),λe D=>?_⟩⟩;have:=bx h (w-c) e (i.2.1 I);rwa[show r-U K e=1 by omega] at this}
{
rintro⟨j,o,n⟩;refine⟨j,λI=>?_,o⟩
by_cases k:I.card=c
{obtain⟨A,y⟩:=n I k;exact(lk h x (w-c) (d I) A).mpr y}
{rw[j I k];exact ap _}}}
section
variable {K:Type*} [aa K]
lemma gF {r s:ℕ} (i:u K r→ₗ[K] u K s) (v:u K r) (y:W K r):Q i (G v y)=G (i v) (Q i y):=by{
have ad:∀(c:an (Fin r)) (f:ac (Fin r) K),Q i (G v (λe=>if e=c then f else 0))=G (i v) (Q i (λe=>if e=c then f else 0)):=by{
intro c f;have ab:(λe=>if e=c then f else 0)=O f (λe=>if e=c then (1:ac (Fin r) K) else 0):=by funext e;simp[O]
rw[ab,hT,e6,e6,hT];congr 1;have D:∀(h:an (Fin r)) (j:Fin r->W K r),Q i (∑d∈h,j d)=∑d∈h,Q i (j d):=by{
intro h j;induction h using b3 with
| empty=>exact cL i
| insert b h k n=>rw[ce k,fM,n,ce k]}
have L:∀(h:an (Fin r)) (F:Fin r->u K s) (o:W K s),G (∑d∈h,F d) o=∑d∈h,G (F d) o:=by{
intro h F o;induction h using b3 with
| empty=>rw[f3,f3,fl]
| insert b h k n=>rw[ce k,d0,n,ce k]}
have ak:G v (λe=>if e=c then (1:ac (Fin r) K) else 0)=∑d:Fin r,O (C (v d)) (N d (λe=>if e=c then 1 else 0)):=by funext e;simp[G,O]
have V:i v=∑d:Fin r,v d•i (Z d 1):=by{
have ai:v=∑d:Fin r,v d•(Z d 1:u K r):=by ext ao;simp[aJ,dr]
conv_lhs=>rw[ai,bN];exact aH rfl λd _=>c5 i _ _}
have P:∀(h:an (Fin r)),Q i (λe=>if e=h then (1:ac (Fin r) K) else 0)=aV i h:=by{
intro h;funext e;simp only[Q,O,aJ];rw[cw h]
{simp}
{intro am _ T;simp[T]}
{intro Y;exact(Y (aB h)).elim}}
rw[ak,D,V,L,P c];refine aH rfl λd _=>?_;rw[e6,linSubst_C,md];have:∀(a:K) (o:W K s),O (C a) o=a•o:=λa o=>by funext e;simp[O,bs]
rw[this];congr 1
by_cases E:d∈c
{
have H:N d (λe=>if e=c then (1:ac (Fin r) K) else 0)=0:=by{
funext e;simp only[N,aM]
by_cases x:d∈e
{rw[aw x];have M:e.erase d≠c:=λz=>ey d e (z.symm ▸ E);rw[al M,ag]}
{rw[al x]}}
rw[H,cL,<-eQ E];have J:=fH i d (c.erase d) (ey d c);have U:aV i (insert d (c.erase d))=O (C (ah K d (c.erase d))) (G (i (Z d 1)) (aV i (c.erase d))):=by rw[J];funext e;simp only[O,bi,bs,<-ds,<-bk,<-aL,ah,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]
rw[U,hT,da];funext e;simp[O]}
{
have H:N d (λe=>if e=c then (1:ac (Fin r) K) else 0)=O (C (ah K d c)) (λe=>if e=insert d c then (1:ac (Fin r) K) else 0):=by{
funext e;simp only[N,O]
by_cases x:d∈e
{
rw[aw x];by_cases A:e=insert d c
{rw[aw A,A,dX E,aw rfl]}
{have M:e.erase d≠c:=λz=>A (by rw[<-z,eQ x]);rw[al A,al M,ag,ag]}}
{rw[al x,al (λz=>x (by rw[z];exact cD d c)),ag]}}
have J:=fH i d c E;rw[H,e6,linSubst_C,P,J];funext e;simp only[O,bi,bs,<-ds,<-bk,<-aL,ah,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]}}
have S:y=∑c:an (Fin r),(λe=>if e=c then y c else 0):=by funext e;simp
conv_lhs=>rw[S]
conv_rhs=>rw[S]
have L:∀(h:an (an (Fin r))) (j:an (Fin r)->W K r),G v (∑c∈h,j c)=∑c∈h,G v (j c):=by{
intro h j;induction h using b3 with
| empty=>rw[f3,bl,f3]
| insert b h k n=>rw[ce k,cG,n,ce k]}
have D:∀(h:an (an (Fin r))) (j:an (Fin r)->W K r),Q i (∑c∈h,j c)=∑c∈h,Q i (j c):=by{
intro h j;induction h using b3 with
| empty=>exact cL i
| insert b h k n=>rw[ce k,fM,n,ce k]}
have af:∀(h:an (an (Fin r))) (j:an (Fin r)->W K s),G (i v) (∑c∈h,j c)=∑c∈h,G (i v) (j c):=by{
intro h j;induction h using b3 with
| empty=>rw[f3,bl,f3]
| insert b h k n=>rw[ce k,cG,n,ce k]}
rw[L,D,D,af];exact aH rfl λc _=>ad c (y c)}
lemma i2 {r s t:ℕ} (c:u K r→ₗ[K] u K s) (d:u K s→ₗ[K] u K t) (e:W K r):Q d (Q c e)=Q (d.comp c) e:=by{
have x:∀(I:an (Fin r)),Q d (aV c I)=aV (d.comp c) I:=by{
intro I;induction I using b3 with
| empty=>{
simp only[aV,ky,bm,Q];rw[cw ∅]
{funext i;simp[b7,ky,bm,O]}
{intro i _ D;funext K';simp[b7,D,O]}
{intro z;exact(z (aB ∅)).elim}}
| insert a I n F=>{
have y:=fH c a I n;have E:=fH (d.comp c) a I n;have L:((-1:K)^(I.filter (.<a)).card)*((-1:K)^(I.filter (.<a)).card)=1:=by simp[<-cr,<-cJ,cI]
have o:aV c (insert a I)=O (C ((-1:K)^(I.filter (.<a)).card)) (G (c (Z a 1)) (aV c I)):=by rw[y];funext i;simp only[O,bi,bs,<-ds,<-bk,<-aL,ah,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]
have A:aV (d.comp c) (insert a I)=O (C ((-1:K)^(I.filter (.<a)).card)) (G ((d.comp c) (Z a 1)) (aV (d.comp c) I)):=by rw[E];funext i;simp only[O,bi,bs,<-ds,<-bk,<-aL,ah,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]
rw[o,A,e6,linSubst_C,gF,F];rfl}}
have H:∀(h:an (an (Fin r))) (j:an (Fin r)->W K s),Q d (∑I∈h,j I)=∑I∈h,Q d (j I):=by{
intro h j;induction h using b3 with
| empty=>exact cL d
| insert b h k J=>rw[ce k,fM,J,ce k]}
calc Q d (Q c e)
_=Q d (∑I:an (Fin r),O (aF c (e I)) (aV c I)):=rfl
_=∑I:an (Fin r),Q d (O (aF c (e I)) (aV c I)):=H _ _
_=∑I:an (Fin r),O (aF d (aF c (e I))) (Q d (aV c I)):=aH rfl λI _=>e6 _ _ _
_=∑I:an (Fin r),O (aF (d.comp c) (e I)) (aV (d.comp c) I):=aH rfl λI _=>by rw[show (aF d) ((aF c) (e I))=((aF d).comp (aF c)) (e I) from rfl,<-i1,x I]
_=Q (d.comp c) e:=rfl}
lemma cY {r s:ℕ} (c:u K r≃ₗ[K] u K s) (d:W K r):Q (q c.symm) (Q (q c) d)=d:=by{rw[i2,show (q c.symm).comp (q c)=LinearMap.id by ext e;simp,nb]}
lemma d8 {r s:ℕ} (c:u K r→ₗ[K] u K s) {h:ℕ} {j:W K r} (z:ca h j):ca h (Q c j):=by{
have x:∀(I:an (Fin r)),ca I.card (aV c I):=by{
intro I;induction I using b3 with
| empty=>{
intro d e;simp only[aV,ky,bm,b7];exact al (λA=>e (by subst A;rfl))}
| insert a I k o=>{
have E:=fH c a I k;have F:((-1:K)^(I.filter (.<a)).card)*((-1:K)^(I.filter (.<a)).card)=1:=by simp[<-cr,<-cJ,cI]
have D:aV c (insert a I)=O (C ((-1:K)^(I.filter (.<a)).card)) (G (c (Z a 1)) (aV c I)):=by rw[E];funext d;simp only[O,bi,bs,<-ds,<-bk,<-aL,ah,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]
rw[D,dJ k];intro d e;simp only[O];have y:G (c (Z a 1)) (aV c I) d=0:=by{
simp only[G];refine bo λi _=>?_;simp only[N];split_ifs with hi
{
have H:=eb.mpr ⟨i,hi⟩;have:(d.erase i).card≠I.card:=by have:=cS hi;omega
rw[o _ this,ag,ag]}
{rw[ag]}}
rw[y,ag]}}
intro d e;simp only[Q,aJ,O];refine bo λI _=>?_
by_cases n:I.card=h
{subst n;rw[x I d e,ag]}
{rw[z I n,bH,cq]}}
lemma bW {r s:ℕ} (i:u K r→ₗ[K] u K s) (T:gC i) (o:ae (u K r)) (w n:ℕ) {z:W K r} (y:z∈Y o w n):Q i z∈Y (o.map i) w n:=by{
refine⟨d8 i y.1,λE=>?_,λaf=>by rw[y.2.2 af,cL]⟩;simp only[Q,aJ,O];refine bq _ λI _=>?_;have ag:aF i (z I)∈cQ (o.map i) (w-n):=j4 i T o (w-n) (y.2.1 I);have L:∀(j:ae (u K s)) (h:W K s),(∀e,∃d:K,h e=C d)->∀e,∃d:K,bm j h e=C d:=by{
intro j;induction j with
| nil=>intro h A;exact A
| cons v j ab=>{
intro h A e;simp only[bm,G];have V:∀(k:an (Fin s)) (D:Fin s->ac (Fin s) K),(∀c∈k,∃d:K,D c=C d)->∃d:K,∑c∈k,D c=C d:=by{
intro k D F;induction k using b3 with
| empty=>exact⟨0,by simp⟩
| insert a k J ad=>{
obtain⟨U,H⟩:=F a (cD a k);obtain⟨P,M⟩:=ad λc Z=>F c (ew Z);exact⟨U+P,by rw[ce J,H,M,bY]⟩}}
have S:gR G h (v::j) e=∑c:Fin s,C (v c)*N c (bm j h) e:=by change (G v (bm j h)) e=_;simp[G,O,aJ]
rw[S];refine V _ _ λc _=>?_;simp only[N];split_ifs
{obtain⟨d,x⟩:=ab h A (e.erase c);exact⟨v c*(ah K c (e.erase c)*d),by rw[x,aL,aL]⟩}
{exact⟨0,by simp⟩}}}
obtain⟨d,x⟩:=L _ (b7 K s) (λe=>by{
simp only[b7];split_ifs
{exact⟨1,bV C |>.symm⟩}
{exact⟨0,bH C |>.symm⟩}}) E
rw[show aV i I E=C d from x,bz,<-dt];exact ay _ d ag}
lemma jZ {r s:ℕ} (e:u K r≃ₗ[K] u K s) (h:ae (u K r)) (w c:ℕ):HasCohom h w c ↔ HasCohom (h.map (q e)) w c:=by{
have j:∀{a b:ℕ} (f:u K a≃ₗ[K] u K b) (d:ae (u K a)),HasCohom d w c->HasCohom (d.map (q f)) w c:=by{
intro a b f d ⟨k,x,z,D⟩;refine⟨Q (q f) k,bW (q f) f.surjective d w c x,by rw[cj,z,cL],?_⟩;intro i;apply D
by_cases n:c=0
{simp only[aS,n,↓reduceIte] at i ⊢;rw[<-cY f k,i,cL]}
{
simp only[aS,n,↓reduceIte] at i ⊢;obtain⟨o,E,A⟩:=i;refine⟨Q (q f.symm) o,?_,?_⟩
{have:=bW (q f.symm) f.symm.surjective (d.map (q f)) w (c-1) E;rwa[show (d.map (q f)).map (q f.symm)=d by simp[b1,cK]] at this}
{rw[cj,A,cY]}}}
constructor
{exact j e h}
{intro y;have:=j e.symm (h.map (q e)) y;rwa[show (h.map (q e)).map (q e.symm)=h by simp[b1,cK]] at this}}
def aN {r:ℕ} (m:ℕ) (f:ac (Fin (r+1)) K):ac (Fin r) K:=∑c∈f.support.filter (λc=>c (o r)=m),monomial (ax.symm λd:Fin r=>c d.castSucc) (coeff c f)
lemma bD {r:ℕ} (m:ℕ) (f:ac (Fin (r+1)) K) (α:Fin r→₀ℕ):coeff α (aN m f)=coeff (ax.symm (bv (λd=>α d) m)) f:=by{
classical
let e:Fin (r+1)→₀ℕ:=ax.symm (bv (λd=>α d) m);simp only[aN,bN,dj];have k:∀c:Fin (r+1)→₀ℕ,(c (o r)=m/\ax.symm (λd:Fin r=>c d.castSucc)=α) ↔ c=e:=by{
intro c;constructor
{rintro⟨z,D⟩;ext u;refine av (by simpa[e] using z) (λd=>?_) u;have:=au (λA:Fin r→₀ℕ=>A d) D;simpa[e] using this}
{rintro rfl;refine⟨by simp[e],?_⟩;ext d;simp[e]}}
change coeff α (∑c∈f.support.filter (λc=>c (o r)=m),monomial (ax.symm λd:Fin r=>c d.castSucc) (coeff c f))=coeff e f;rw[fQ]
by_cases n:e∈f.support.filter (λc=>c (o r)=m)
{
rw[cw e]
{have x:=((k e).mpr rfl).2;simp only[dj,x,↓reduceIte]}
{intro c j E;have h:ax.symm (λd:Fin r=>c d.castSucc)≠α:=λi=>E ((k c).mp ⟨(ad.mp j).2,i⟩);simp only[dj,h,↓reduceIte]}
{intro i;exact(i n).elim}}
{
rw[bo]
{have h:e ∉ f.support:=λy=>n (ad.mpr ⟨y,by simp[e]⟩);exact(fG.mp h).symm}
{intro c j;have h:ax.symm (λd:Fin r=>c d.castSucc)≠α:=λi=>n (((k c).mp ⟨(ad.mp j).2,i⟩) ▸ j);simp only[dj,h,↓reduceIte]}}}
lemma fa {r:ℕ} (m:ℕ) (f c:ac (Fin (r+1)) K):aN m (f+c)=aN m f+aN m c:=by{ext α;simp[bD]}
lemma kq {r:ℕ} (m:ℕ) (f c:ac (Fin (r+1)) K):aN m (f-c)=aN m f-aN m c:=by{ext α;simp[bD]}
lemma kr {r:ℕ} (m:ℕ) (f:ac (Fin (r+1)) K):aN m (-f)=-aN m f:=by{ext α;simp[bD]}
lemma aY {r:ℕ} (m:ℕ):aN m (0:ac (Fin (r+1)) K)=0:=by{ext α;simp[bD]}
lemma cO {r:ℕ} (m:ℕ) (a:K) (f:ac (Fin (r+1)) K):aN m (C a*f)=C a*aN m f:=by{ext α;simp[bD]}
lemma d2 {r:ℕ} {i:Type*} (m:ℕ) (c:an i) (h:i->ac (Fin (r+1)) K):aN m (∑d∈c,h d)=∑d∈c,aN m (h d):=by{
classical induction c using b3 with
| empty=>simp[aY]
| insert a c e j=>rw[ce e,fa,j,ce e]}
lemma gX {r e m:ℕ}
 {f:ac (Fin (r+1)) K} (h:f.IsHomogeneous e):(aN m f).IsHomogeneous (e-m):=by{intro α d;rw[bD] at d;have c:=h d;rw[bf,bp _ _ (λ_=>rfl),bO] at c;simp only[hz,d9,gM] at c;rw[bf,bp _ _ (λ_=>rfl)];simp only[ez,du,ci] at c ⊢;omega}
lemma dT {r c m:ℕ}
 {f:ac (Fin (r+1)) K} (e:f.IsHomogeneous c) (i:c< m):
 aN m f=0:=by{ext α;rw[bD,eL];by_contra h;have d:=e h;rw[bf,bp _ _ (λ_=>rfl),bO] at d;simp only[hz,d9,gM,ez,du,ci] at d;omega}
lemma gn {r:ℕ} (m:ℕ) (c:Fin r) (f:ac (Fin (r+1)) K):aN m (aA c.castSucc f)=aA c (aN m f):=by{
ext α;rw[bD,eK,eK,bD];congr 1;congr 1
{
ext k;refine av ?_ ?_ k
{simp[cs (aO c).symm]}
{
intro d;by_cases e:d=c
{subst e;simp}
{have h:d≠c:=e;have i:d.castSucc≠c.castSucc:=λj=>e (ck _ j);simp[cs h,cs i]}}}
{simp}}
lemma jN {r:ℕ} (m:ℕ) (f:ac (Fin (r+1)) K):aN m (aA (o r) f)=C ((m+1:ℕ):K)*aN (m+1) f:=by{
ext α;rw[bD,eK,c7,bD];have e:(ax.symm (bv (λc=>α c) m)+bn (o r) 1)=ax.symm (bv (λc=>α c) (m+1)):=by ext d;refine av (by simp) (λc=>by simp[cs (aO c)]) d
rw[e];simp[bz]}
lemma gY {r i e:ℕ}
 {f:ac (Fin (r+1)) K} (y:f.IsHomogeneous i) (A:aq (cp K ((λc:Fin (r+1)=>Z c (1:K)) ''((af.filter λc:Fin (r+1)=>c.val<r):Set (Fin (r+1))))) e f):
 ∀d∈f.support,d (o r)<=i-e:=by{
let h:=af.filter λc:Fin (r+1)=>c.val<r;intro d k;have u:e<=∑c∈h,d c:=(cn h e f).mp A d k;have x:∑c:Fin (r+1),d c=i:=by have:=y (ar.mp k);rw[bf,bp _ _ (λ_=>rfl)] at this;simpa using this
rw[bO] at x;have z:∑c∈h,d c=∑c:Fin r,d c.castSucc:=by refine cE (λc D=>⟨c.val,(ad.mp D).2⟩) (λ_ _=>aB _) (λa _ b _ n=>Fin.ext (by simpa using au Fin.val n)) (λj _=>⟨j.castSucc,by simp[h,j.2],by ext;rfl⟩) (λ_ _=>rfl)
rw[z] at u;omega}
lemma dx {r m:ℕ}
 {f:ac (Fin (r+1)) K} (d:∀c∈f.support,c (o r)< m):
 aN m f=0:=by{ext α;rw[bD,eL];by_contra e;have:=d _ (ar.mpr e);simp at this}
lemma iM {r H:ℕ} (k:aj K (u K r)) {f:ac (Fin (r+1)) K} (T:aq (k.map (A r)) H f):∀m:ℕ,aq k H (aN m f):=by{
have M:∀(c:Fin r) (m:ℕ) (d:ac (Fin (r+1)) K),aN m (X c.castSucc*d)=X c*aN m d:=by{
intro c m d;ext y;rw[bD,gb,gb]
by_cases z:c∈y.support
{
have E:c.castSucc∈(ax.symm (bv (λj=>y j) m)).support:=by simpa using z
simp only[z,E,↓reduceIte,bD];congr 1;ext j;refine av ?_ ?_ j
{simp[cs (aO c).symm]}
{
intro i;by_cases D:i=c
{subst D;simp}
{have Y:i≠c:=D;have ai:i.castSucc≠c.castSucc:=λW=>D (ck _ W);simp[cs Y,cs ai]}}}
{
have E:c.castSucc ∉ (ax.symm (bv (λj=>y j) m)).support:=by simpa using z
simp only[z,E,↓reduceIte]}}
have ak:∀(m:ℕ) (d:ac (Fin (r+1)) K),aN m (X (o r)*d)=if m=0 then 0 else aN (m-1) d:=by{
intro m d;ext y;rw[bD,gb]
by_cases L:m=0
{subst L;simp}
{
simp only[L,↓reduceIte,bD];have P:o r∈(ax.symm (bv (λc=>y c) m)).support:=by simp;omega
rw[aw P];congr 1;ext j;refine av (by simp) (λc=>by simp[cs (aO c)]) j}}
have ad:∀(h:u K r) (m:ℕ) (d:ac (Fin (r+1)) K),aN m (V (A r h)*d)=V h*aN m d:=by{
intro h m d;have O:V (A r h)=∑c:Fin r,C (h c)*X c.castSucc:=by simp only[V,A];rw[bO];simp
rw[O,fK,d2,V,fK];exact aH rfl λc _=>by rw[bk,cO,M,bk]}
have Z:∀(e:ℕ) (s n:ac (Fin (r+1)) K),(∀m,aN m n∈dm k^e)->∀m,aN m (s*n)∈dm k^e:=by{
intro e s n ah
induction s using fU with
| C ao=>intro m;rw[cO];exact fF _ _ (ah m)
| add am ap Q U=>intro m;rw[gh,fa];exact ga _ (Q m) (U m)
| mul_X s i N=>{
intro m;rw[show s*X i*n=X i*(s*n) by ring];refine av ?_ (λc=>?_) i
{
rw[ak];split_ifs
{exact kR _}
{exact N (m-1)}}
{rw[M];exact fF _ _ (N m)}}}
suffices∀(e:ℕ) (p:ac (Fin (r+1)) K),p∈dm (k.map (A r))^e->∀m,aN m p∈dm k^e from
 this H f T
intro e;induction e with
| zero=>intro _ _ _;rw[ej,nq];exact mH
| succ e af=>{
intro p J;rw[dH] at J;refine iw J ?_ (λF al x G m=>by rw[fa];exact ga _ (x m) (G m));intro a S b ab;rw[bz a b];refine dU ?_ (λm=>by simp[aY]) (λF al _ _ x G m=>by rw[gh,fa];exact ga _ (x m) (G m)) (λs F _ x m=>by rw[du,bk];exact Z (e+1) s (F*a) x m) ab;rintro _ ⟨v,⟨h,ag,rfl⟩,rfl⟩ m;rw[ad h m a,dH,bz];exact h0 (fp ⟨h,ag,rfl⟩) (af a S m)}}
lemma en {r m₁ m₂:ℕ}
 {p j:ac (Fin (r+1)) K}
 (G:∀J∈p.support,J (o r)<=m₁) (F:∀J∈j.support,J (o r)<=m₂):
 aN (m₁+m₂) (p*j)=aN m₁ p*aN m₂ j:=by{
ext α;rw[bD,fP,fP];let i:Fin (r+1)→₀ℕ:=ax.symm (bv (λd=>α d) (m₁+m₂));let P:=cX.antidiagonal i |>.filter λc=>c.1∈p.support/\c.2∈j.support;let N:=cX.antidiagonal α |>.filter λc=>
 ax.symm (bv (λd=>c.1 d) m₁)∈p.support/\
 ax.symm (bv (λd=>c.2 d) m₂)∈j.support
have V:∑c∈cX.antidiagonal i,coeff c.1 p*coeff c.2 j=∑c∈P,coeff c.1 p*coeff c.2 j:=by{
symm;refine iX (mG _ _) λc n z=>?_;simp only[P,ad,n,dl,not_and_or,fG] at z;rcases z with u | k
{rw[u,cq]}
{rw[k,ag]}}
have U:∑c∈cX.antidiagonal α,coeff c.1 (aN m₁ p)*coeff c.2 (aN m₂ j)=∑c∈N,coeff c.1 (aN m₁ p)*coeff c.2 (aN m₂ j):=by{
symm;refine iX (mG _ _) λc n z=>?_;simp only[N,ad,n,dl,not_and_or,fG] at z;simp only[bD];rcases z with u | k
{rw[u,cq]}
{rw[k,ag]}}
rw[V,U];refine cE (λc _=>(ax.symm λd=>c.1 d.castSucc,ax.symm λd=>c.2 d.castSucc)) ?_ ?_ ?_ ?_
{
intro c n;obtain⟨D,H,E⟩:=ad.mp n;have x:=cX.mem_antidiagonal.mp D;have ai:c.1 (o r)+c.2 (o r)=m₁+m₂:=by have:=au (λe:Fin (r+1)→₀ℕ=>e (o r)) x;simpa[i] using this
have u:c.1 (o r)=m₁:=by have:=G c.1 H;have:=F c.2 E;omega
have k:c.2 (o r)=m₂:=by omega
have y:ax.symm (bv (λd:Fin r=>c.1 d.castSucc) m₁)=c.1:=by ext h;refine av (by simpa using u.symm) (λd=>by simp) h
have A:ax.symm (bv (λd:Fin r=>c.2 d.castSucc) m₂)=c.2:=by ext h;refine av (by simpa using k.symm) (λd=>by simp) h
refine ad.mpr ⟨cX.mem_antidiagonal.mpr ?_,by simpa[y] using H,by simpa[A] using E⟩;ext d;have:=au (λe:Fin (r+1)→₀ℕ=>e d.castSucc) x;simpa[i] using this}
{
intro a M b L O;have W:=(ad.mp M).2.1;have Z:=(ad.mp M).2.2;have ab:=cX.mem_antidiagonal.mp (ad.mp M).1;have T:=(ad.mp L).2.1;have S:=(ad.mp L).2.2;have af:=cX.mem_antidiagonal.mp (ad.mp L).1;have am:a.1 (o r)=m₁/\a.2 (o r)=m₂:=by have:=au (λe:Fin (r+1)→₀ℕ=>e (o r)) ab;have:=G a.1 W;have:=F a.2 Z;simp[i] at*;omega
have al:b.1 (o r)=m₁/\b.2 (o r)=m₂:=by have:=au (λe:Fin (r+1)→₀ℕ=>e (o r)) af;have:=G b.1 T;have:=F b.2 S;simp[i] at*;omega
have y:=au Prod.fst O;have A:=au Prod.snd O;apply Prod.ext<;>ext h<;>refine av (by omega) (λd=>?_) h
{exact by simpa using au (λe:Fin r→₀ℕ=>e d) y}
{exact by simpa using au (λe:Fin r→₀ℕ=>e d) A}}
{
intro Q Y;obtain⟨D,ak,ah⟩:=ad.mp Y;have x:=cX.mem_antidiagonal.mp D;refine⟨(ax.symm (bv (λd=>Q.1 d) m₁),ax.symm (bv (λd=>Q.2 d) m₂)),ad.mpr ⟨cX.mem_antidiagonal.mpr ?_,ak,ah⟩,?_⟩
{ext h;refine av (by simp[i]) (λd=>by have:=au (λe:Fin r→₀ℕ=>e d) x;simpa[i] using this) h}
{apply Prod.ext<;>ext d<;>simp}}
{
intro c n;obtain⟨D,H,E⟩:=ad.mp n;have x:=cX.mem_antidiagonal.mp D;have ai:c.1 (o r)+c.2 (o r)=m₁+m₂:=by have:=au (λe:Fin (r+1)→₀ℕ=>e (o r)) x;simpa[i] using this
have u:c.1 (o r)=m₁:=by have:=G c.1 H;have:=F c.2 E;omega
have k:c.2 (o r)=m₂:=by omega
have y:ax.symm (bv (λd:Fin r=>c.1 d.castSucc) m₁)=c.1:=by ext h;refine av (by simpa using u.symm) (λd=>by simp) h
have A:ax.symm (bv (λd:Fin r=>c.2 d.castSucc) m₂)=c.2:=by ext h;refine av (by simpa using k.symm) (λd=>by simp) h
simp only[bD];rw[show (ax.symm (bv (λd=>(ax.symm λd=>c.1 d.castSucc) d) m₁))=c.1 from by simpa using y,
 show (ax.symm (bv (λd=>(ax.symm λd=>c.2 d.castSucc) d) m₂))=c.2 from by simpa using A]}}
lemma eZ {r:ℕ} (m:ℕ) (f:ac (Fin r) K):aN m (a3 aP f)=if m=0 then f else 0:=by{
ext α;rw[bD]
by_cases d:m=0
{
subst d;simp only[↓reduceIte];have c:ax.symm (bv (λe=>α e) 0)=hZ aP α:=by{
ext h;refine av ?_ ?_ h
{simp[lB]}
{intro e;simp[Finsupp.mapDomain_apply (ck r)]}}
rw[c,coeff_rename_mapDomain aP (ck r)]}
{simp only[d,↓reduceIte,eL];refine coeff_rename_eq_zero aP f _ λj c=>?_;have:=au (λi:Fin (r+1)→₀ℕ=>i (o r)) c;simp[lB] at this;omega}}
lemma cC {r:ℕ} (f:ac (Fin r) K):∀c∈(a3 aP f).support,c (o r)=0:=by{
intro c h;by_contra i;have:=eZ (c (o r)) f;rw[al i] at this;let α:Fin r→₀ℕ:=ax.symm λd=>c d.castSucc;have e:=au (coeff α) this;rw[bD,eL] at e;have k:ax.symm (bv (λd=>α d) (c (o r)))=c:=by ext j;refine av (by simp) (λd=>by simp[α]) j
rw[k] at e;exact(ar.mp h) e}
lemma jC {r:ℕ} (f:ac (Fin r) K):aA (o r) (a3 aP f)=0:=by{
induction f using fU with
| C a=>simp
| add p h c e=>simp[bY,c,e]
| mul_X p d c=>simp[aL,rename_X,eW,c,ht,b8 (aO d).symm]}
lemma lf {r:ℕ} (c:Fin r) (f:ac (Fin r) K):aA c.castSucc (a3 aP f)=a3 aP (aA c f):=by{
induction f using fU with
| C a=>simp
| add p k h j=>simp[bY,h,j]
| mul_X p e h=>{
simp only[aL,rename_X,eW,h,ht,bY]
by_cases d:e=c
{subst d;simp}
{simp[b8 (Ne.symm d),b8 (show c.castSucc≠e.castSucc from λi=>d (ck _ i).symm),b8 (show e≠c from d),b8 (show e.castSucc≠c.castSucc from λi=>d (ck _ i))]}}}
lemma dn {r c:ℕ}
 {f:ac (Fin r) K} (h:f.IsHomogeneous c):(a3 aP f).IsHomogeneous c:=by{
have j:a3 aP f=∑m∈f.support,monomial (hZ aP m) (coeff m f):=by{
conv_lhs=>rw[ek f,bN]
exact aH rfl λm _=>rename_monomial _ _ _}
rw[j];refine IsHomogeneous.sum _ _ _ λm i=>isHomogeneous_monomial _ ?_;have d:=h (ar.mp i);change (hZ aP m).sum (λ_ e=>e)=c;rw[Finsupp.sum_mapDomain_index (λ_=>rfl) (λ_ _ _=>rfl)];rw[bf] at d;simpa using d}
end
lemma fj {K:Type*} [bb K] {r c:ℕ} (i:aj K (u K (r+1))) (d:aj K (u K r)) (z:d.map (A r)<=i)
 {f:ac (Fin r) K} (H:aq d c f):
 aq i c (a3 aP f):=by{
have L:dm (d.map (A r))<=dm i:=Ideal.span_mono λ_ ⟨v,hv,he⟩=>⟨v,z hv,he⟩;have y:dm (d.map (A r))^c<=dm i^c:=pow_le_pow_left' L c;refine y ?_;have x:∀(h:ℕ) (p:ac (Fin r) K),p∈dm d^h->a3 aP p∈dm (d.map (A r))^h:=by{
intro h;induction h with
| zero=>intro _ _;rw[ej,nq];exact mH
| succ h J=>{
intro p n;rw[dH] at n;refine iw n ?_ (λo G e k=>by rw[bY];exact ga _ e k);intro a E b D;rw[aL,dH];refine h0 (J a E) ?_;refine dU ?_ (by simp) (λo G _ _ e k=>by rw[bY];exact ga _ e k) (λs o _ e=>by rw[du,aL];exact fF _ _ e) D;rintro _ ⟨j,F,rfl⟩;have M:a3 aP (V j)=V (A r j):=by simp only[V,bN,aL,eN,rename_X,A];rw[bO];simp
rw[M];exact fp ⟨A r j,⟨j,F,rfl⟩,rfl⟩}}
exact x c f H}
section
variable {K:Type*} [aa K]
def aC {r:ℕ} (m:ℕ) (c:W K (r+1)):W K r:=λI=>aN m (c (I.map am))
def ai {r:ℕ} (m:ℕ) (c:W K (r+1)):W K r:=λI=>C ((-1:K)^I.card)*aN m (c (insert (o r) (I.map am)))
def P {r:ℕ} (α:W K r):W K (r+1):=λc=>if o r∈c then 0 else
 a3 aP (α (af.filter λd:Fin r=>d.castSucc∈c))
lemma fb {r:ℕ} (α:W K r) (I:an (Fin r)):P α (I.map am)=a3 aP (α I):=by{
have c:o r ∉ I.map am:=by simp[aO]
simp only[P,c,↓reduceIte];congr 2;ext d;simp[b9]}
lemma d7 {r k:ℕ} {α:W K r} (n:ca k α):ca k (P α):=by{
intro j y;simp only[P];split_ifs with hl
{rfl}
{
have x:(af.filter λc:Fin r=>c.castSucc∈j).card=j.card:=by{refine hh (λc _=>c.castSucc) (λc u=>(ad.mp u).2) (λa _ b _ d=>ck _ d) (λe i=>by have h:e≠o r:=λd=>hl (d ▸ i);exact⟨e.castPred h,by simp[i],mZ e h⟩)}
rw[n _ (by omega),bH]}}
lemma e8 {r:ℕ} (α:W K r):M (P α)=P (M α):=by{
funext J;simp only[M,N,P];split_ifs with hl
{
rw[bo];intro c _
by_cases d:c∈J
{
rw[aw d]
by_cases n:c=o r
{subst n;have y:o r ∉ J.erase (o r):=ey _ _;rw[al y,jC,ag]}
{rw[aw (a2.mpr ⟨Ne.symm n,hl⟩),bH,ag]}}
{rw[al d]}}
{
rw[bO];simp only[hl,↓reduceIte,jC,ag,aW];rw[bN];refine aH rfl λi _=>?_
by_cases k:i.castSucc∈J
{
have j:o r ∉ J.erase i.castSucc:=λA=>hl (dV A);have z:i∈af.filter (λc:Fin r=>c.castSucc∈J):=by simp[k]
simp only[k,j,z,↓reduceIte,aL,eN,lf];congr 1
{
congr 1;simp only[ah];congr 1;refine hh (λc d=>c.castPred (λh=>j (h ▸ (ad.mp d).1))) (λc d=>by{
have e:=ad.mp d;have u:c.castPred (λh=>j (h ▸ (ad.mp d).1))< i:=by exact Fin.lt_def.mpr e.2
exact ad.mpr ⟨a2.mpr ⟨ne_of_lt u,by simp only[ad,aB,dl,mZ];exact dV e.1⟩,u⟩}) (λa _ b _ h=>by have:=au Fin.val h;exact Fin.ext (by simpa using this)) (λc d=>by
 have e:=ad.mp d;exact⟨c.castSucc,ad.mpr ⟨a2.mpr ⟨λD=>(a2.mp e.1).1 (ck _ D),(ad.mp (a2.mp e.1).2).2⟩,e.2⟩,Fin.castPred_castSucc ..⟩)}
{
have x:af.filter (λc:Fin r=>c.castSucc∈J.erase i.castSucc)=(af.filter (λc:Fin r=>c.castSucc∈J)).erase i:=by ext c;simp[b9]
rw[x]}}
{simp[k]}}}
lemma f5 {r m:ℕ} (j:W K (r+1)) (D:∀z k,k∈(j z).support->k (o r)<=m):aC m (M j)=M (aC m j):=by{
funext I;simp only[aC,M,N,aJ];rw[bO];have y:o r ∉ I.map am:=by simp[aO]
simp only[y,↓reduceIte,aW];have A:aN m (∑c:Fin r,if c.castSucc∈I.map am then C (ah K c.castSucc ((I.map am).erase c.castSucc))*aA c.castSucc (j ((I.map am).erase c.castSucc)) else 0)=∑c:Fin r,aN m (if c.castSucc∈I.map am then C (ah K c.castSucc ((I.map am).erase c.castSucc))*aA c.castSucc (j ((I.map am).erase c.castSucc)) else 0):=d2 _ _ _;rw[A];refine aH rfl λc _=>?_
by_cases n:c∈I
{
have x:c.castSucc∈I.map am:=bX.mpr ⟨c,n,rfl⟩;simp only[n,x,↓reduceIte,cO,gn];congr 1
{
congr 1;simp only[ah];congr 1;have u:(I.map am).erase c.castSucc=(I.erase c).map am:=by{
ext k;simp only[a2,bX,dK];constructor
{rintro⟨i,d,h,rfl⟩;exact⟨d,⟨λe=>i (e ▸ rfl),h⟩,rfl⟩}
{rintro⟨d,⟨i,h⟩,rfl⟩;exact⟨λe=>i (ck _ e),d,h,rfl⟩}}
rw[u,iY,dh];rfl}
{
have u:(I.map am).erase c.castSucc=(I.erase c).map am:=by{
ext k;simp only[a2,bX,dK];constructor
{rintro⟨i,d,h,rfl⟩;exact⟨d,⟨λe=>i (e ▸ rfl),h⟩,rfl⟩}
{rintro⟨d,⟨i,h⟩,rfl⟩;exact⟨λe=>i (ck _ e),d,h,rfl⟩}}
rw[u]}}
{
have x:c.castSucc ∉ I.map am:=by simp[n,b9]
simp only[n,x,↓reduceIte,aY,ag,bA]}}
lemma gH {r m:ℕ} (e:W K (r+1)) (G:∀H c,c∈(e H).support->c (o r)<=m):ai m (M e)=-M (ai m e):=by{
funext I;simp only[ai,M,N,aJ,cz,d2];rw[bO];have F:o r ∉ I.map am:=by simp[aO]
have E:o r∈insert (o r) (I.map am):=cD _ _;simp only[E,↓reduceIte,dX F,cO,jN];have x:aN (m+1) (e (I.map am))=0:=dx λc D=>kI (G _ c D);rw[x,ag,ag,aW,bt,<-eE];refine aH rfl λi _=>?_
by_cases d:i∈I
{
have j:i.castSucc∈insert (o r) (I.map am):=ew (bX.mpr ⟨i,d,rfl⟩);simp only[d,j,↓reduceIte,cO,gn];have A:(insert (o r) (I.map am)).erase i.castSucc=insert (o r) ((I.erase i).map am):=by{
rw[hJ (aO i).symm];congr 1;ext c;simp only[a2,bX,dK];constructor
{rintro⟨h,k,n,rfl⟩;exact⟨k,⟨λu=>h (u ▸ rfl),n⟩,rfl⟩}
{rintro⟨k,⟨h,n⟩,rfl⟩;exact⟨λu=>h (ck _ u),k,n,rfl⟩}}
have z:ah K i.castSucc (insert (o r) ((I.erase i).map am))=ah K i (I.erase i):=by simp only[ah,hU,show¬o r< i.castSucc from eY.mpr (k6 _),↓reduceIte,iY,dh];rfl
have y:I.card=(I.erase i).card+1:=(lX d).symm;rw[A,z,y,dH];simp only[gi,ci,dS,ig];ring}
{
have j:i.castSucc ∉ insert (o r) (I.map am):=by{simp[d,aO,b9]}
simp only[d,j,↓reduceIte,aY,ag,bA]}}
end
def D (K:Type*) [aa K] (r:ℕ):aj K (u K (r+1)):=cg (gL (R:=K) (φ:=λ_:Fin (r+1)=>K) (o r))
lemma cy {K:Type*} [aa K] (r:ℕ):D K r=cp K ((λc:Fin (r+1)=>Z c (1:K)) ''((af.filter λc:Fin (r+1)=>c.val<r):Set (Fin (r+1)))):=by{
apply dk
{
intro d j;have n:d (o r)=0:=j;have x:d=∑c:Fin r,d c.castSucc•(Z c.castSucc (1:K):u K (r+1)):=by{ext h;refine av (by simp[n]) (λc=>by simp[aJ,dr,b9]) h}
rw[x];exact bq _ λc _=>ay _ _ (cl ⟨c.castSucc,by simp[c.2],rfl⟩)}
{
refine eR.mpr ?_;rintro _ ⟨c,e,rfl⟩;have i:c≠o r:=λk=>by have:=(ad.mp e).2;subst k;simp at this
change (Z c (1:K):u K (r+1)) (o r)=0;simp[b8 (Ne.symm i)]}}
lemma jT {K:Type*} [aa K] {r:ℕ} (c:aj K (u K r)):c.map (A r)<=D K r:=by{rintro _ ⟨d,_,rfl⟩;change bv (α:=λ_=>K) d 0 (o r)=0;simp}
lemma bR {K:Type*} [bb K] (r:ℕ):U K (D K r)=r:=by{let π:u K (r+1)→ₗ[K] K:=gL (R:=K) (φ:=λ_:Fin (r+1)=>K) (o r);have c:=eu π;have d:e7 π=⊤:=gw.mpr λa=>⟨Z (o r) a,by change (Z (o r) a:u K (r+1)) (o r)=a;simp⟩;rw[d,bF,iS,a5] at c;change U K ↥(cg π)=r;omega}
section
variable {K:Type*} [aa K]
lemma az {r:ℕ} (c:u K (r+1)):c∈D K r ↔ c (o r)=0:=Iff.rfl
def ab {r:ℕ} (c:ae (u K (r+1))):
 ae (u K r):=by{classical exact(c.filter (λd=>decide (d∈D K r))).map (S r)}
lemma fZ {r:ℕ} (d:ae (u K (r+1))) (c:aj K (u K r)):z (ab d) c+z d (D K r)=z d (c.map (A r)):=by{
classical
have y:∀i∈D K r,i∈c.map (A r) ↔ S r i∈c:=by{
intro i E;constructor
{rintro⟨F,e,rfl⟩;simpa[S,A] using e}
{intro e;refine⟨S r i,e,?_⟩;ext o;refine av (by simpa[A] using E.symm) (λG=>by simp[A,S]) o}}
induction d with
| nil=>simp[ab,bS]
| cons a d x=>{
by_cases h:a∈D K r
{
have j:a∈c.map (A r) ↔ S r a∈c:=y a h;have n:ab (a::d)=S r a::ab d:=by simp[ab,h]
rw[n,aI,aI,aI,aw h,aQ]
by_cases e:S r a∈c
{simp[e,j.mpr e,x]}
{simp[e,show a ∉ c.map (A r) from λk=>e (j.mp k)];omega}}
{
have j:a ∉ c.map (A r):=λk=>h (jT c k);have n:ab (a::d)=ab d:=by simp[ab,h]
rw[n,aI,aI,al h,al j];omega}}}
end
section
variable {K:Type*} [bb K]
lemma jU {r m w c:ℕ} (d:ae (u K (r+1))) (V:∀j∈d,j≠0) (L:z d (D K r)=m+1)
 {k:W K (r+1)} (e:k∈Y d w c):
 aC m k∈Y (ab d) (w-m) c:=by{
have P:∀j∈ab d,j≠0:=by{
classical
intro j T o;obtain⟨v,Q,rfl⟩:=ba.mp T;obtain⟨O,ah⟩:=co.mp Q;have N:v∈D K r:=cf ah;refine V v O ?_;ext af;refine av (by exact N) (λx=>by simpa[S] using ao o x) af}
rw[bL (ab d) P];refine⟨?_,?_,?_⟩
{
intro I n;simp only[aC];have i:(I.map am).card≠c:=by simp[n]
rw[e.1 _ i,aY]}
{
intro ak;funext I;simp only[aC,aM]
by_cases E:I.card=c
{
subst E
by_cases H:w<I.card
{rw[e.2.2 H,aM,aY]}
{exact dT (aR d (w-I.card) (e.2.1 _)) (by omega)}}
{
have i:(I.map am).card≠c:=by simp[E]
rw[e.1 _ i,aY]}}
{
intro I n;have i:(I.map am).card=c:=by simp[n]
by_cases al:m+c<=w
{
refine⟨?_,?_⟩
{have:=gX (m:=m) (aR d (w-c) (e.2.1 (I.map am)));exact(show w-c-m=w-m-c by omega) ▸ this}
{
intro h ar;let y:=h.map (A r);have M:U K y=U K h:=by{
have J:dp (A (K:=K) r):=λaq ai ag=>by ext x;have:=ao ag x.castSucc;simpa[A] using this
exact cu J h}
have F:=bx d (w-c) y (e.2.1 (I.map am));have Z:=fZ d h;rw[M,show r+1-U K h=2 by omega,<-Z,L] at F;have ad:=iM h F m;exact bd h (by omega) ad}}
{
have o:aC m k I=0:=by{
by_cases G:w<c
{simp[aC,e.2.2 G,aY]}
{exact dT (aR d (w-c) (e.2.1 _)) (by omega)}}
rw[o];exact⟨a1 _ _ _,λ_ _=>ap _⟩}}}
lemma iF {r m w c:ℕ} (d:ae (u K (r+1))) (P:∀j∈d,j≠0) (V:z d (D K r)=m+1)
 {i:W K (r+1)} (h:i∈Y d w c):
 ai m i∈Y (ab d) (w-m-1) (c-1):=by{
by_cases O:c=0
{
subst O;have aw:ai m i=0:=by{
funext I;simp only[ai,aM];have ak:(insert (o r) (I.map am)).card≠0:=by simp
rw[h.1 _ ak,aY,ag]}
rw[aw];exact ap _}
have ad:∀j∈ab d,j≠0:=by{
classical
intro j N k;obtain⟨v,ah,rfl⟩:=ba.mp N;obtain⟨au,al⟩:=co.mp ah;have af:v∈D K r:=cf al;refine P v au ?_;ext J;refine av (by exact af) (λn=>by simpa[S] using ao k n) J}
rw[bL (ab d) ad];have y:∀I:an (Fin r),(insert (o r) (I.map am)).card=I.card+1:=by intro I;rw[dJ (by simp[aO]),dh]
refine⟨?_,?_,?_⟩
{intro I M;simp only[ai];rw[h.1 _ (by rw[y];omega),aY,ag]}
{
intro aC;funext I;simp only[ai,aM]
by_cases aA:I.card=c-1
{
by_cases H:w<c
{rw[h.2.2 H,aM,aY,ag]}
{rw[dT (aR d (w-c) (h.2.1 _)) (by omega),ag]}}
{rw[h.1 _ (by rw[y];omega),aY,ag]}}
{
intro I M
by_cases ax:m+c<=w
{
refine⟨?_,?_⟩
{
have:=gX (m:=m) (aR d (w-c) (h.2.1 (insert (o r) (I.map am))));have L:(C ((-1:K)^I.card)*aN m (i (insert (o r) (I.map am)))).IsHomogeneous (w-c-m):=by simpa using (b5 (Fin r) ((-1:K)^I.card)).mul this
exact(show w-c-m=w-m-1-(c-1) by omega) ▸ L}
{
intro e az;let x:=e.map (A r);have T:U K x=U K e:=by{
have F:dp (A (K:=K) r):=λay aB G=>by ext n;have:=ao G n.castSucc;simpa[A] using this
exact cu F e}
have E:=bx d (w-c) x (h.2.1 (insert (o r) (I.map am)));have ar:=fZ d e;rw[T,show r+1-U K e=2 by omega,<-ar,V] at E;have Q:=iM e E m;change aq e _ (C ((-1:K)^I.card)*aN m _);exact bh e _ (bd e (by omega) Q)}}
{
have k:ai m i I=0:=by{
simp only[ai]
by_cases Z:w<c
{simp[h.2.2 Z,aY]}
{rw[dT (aR d (w-c) (h.2.1 _)) (by omega),ag]}}
rw[k];exact⟨a1 _ _ _,λ_ _=>ap _⟩}}}
lemma e0 {r:ℕ} (e:aj K (u K (r+1))) (V:U K e+1=r+1) (v:u K (r+1)) (M:v ∉ e):∃A:u K (r+1)≃ₗ[K] u K (r+1),e.map (q A)=D K r/\A v=Z (o r) 1:=by{
classical
have N:U K e=r:=by omega
let d:dF (Fin r) K e:=(h5 K e).reindex (iA (by simp[N]));let h:Fin (r+1)->u K (r+1):=bv (λc=>(d c:u K (r+1))) v;have G:LinearIndependent K h:=by{
rw[eD];intro i j;rw[bO] at j;simp only[h,d9,gM] at j;have O:(∑c:Fin r,i c.castSucc•(d c:u K (r+1)))∈e:=bq _ λc _=>ay _ _ (d c).2;have n:i (o r)=0:=by{
by_contra P;have S:v∈e:=by{
have H:i (o r)•v∈e:=by rw[gZ j];exact bP _ O
have:=ay e (i (o r))⁻¹ H;simpa[P] using this}
exact M S}
have T:∑c:Fin r,i c.castSucc•d c=0:=Subtype.ext (by simpa[n] using j);exact λc=>av n (eD.mp d.linearIndependent _ T) c}
let b:dF (Fin (r+1)) K (u K (r+1)):=
 hA G (by simp)
have k:∀c:Fin (r+1),b.equivFun (b c)=Z c 1:=by intro c;ext Q;rw[dF.equivFun_self b c Q];simp[dr,gU]
refine⟨b.equivFun,?_,?_⟩
{
apply dk
{
rintro _ ⟨w,x,rfl⟩;have J:w=∑c:Fin r,(d.repr ⟨w,x⟩ c)•(d c:u K (r+1)):=by have z:=au Subtype.val (d.sum_repr ⟨w,x⟩);rw[g9] at z;exact z.symm
rw[J,bN];refine bq _ λc _=>?_;rw[c5];refine ay _ _ ?_;have L:(d c:u K (r+1))=b c.castSucc:=by simp only[b,eO,h,d9]
rw[L];change b.equivFun (b c.castSucc)∈D K r;rw[k];change (Z c.castSucc (1:K):u K (r+1)) (o r)=0;simp[b8 (aO c).symm]}
{rw[cy];refine eR.mpr ?_;rintro _ ⟨c,F,rfl⟩;have y:c.val<r:=(ad.mp F).2;refine⟨b c,?_,k c⟩;have E:c=(⟨c.val,y⟩:Fin r).castSucc:=rfl;rw[E];simp only[b,eO,h,d9];exact(d ⟨c.val,y⟩).2}}
{
have:v=b (o r):=by simp[b,eO,h]
rw[this];exact k (o r)}}
end
section
variable {K:Type*} [aa K]
def aK {r:ℕ} (e:ae (u K (r+1))) (d:aj K (u K (r+1))):ac (Fin (r+1)) K:=by classical exact((e.filter (λc=>decide (c ∉ d))).map V).prod
lemma gr {r:ℕ} (d:ae (u K (r+1))) (e:aj K (u K (r+1))):(aK d e).IsHomogeneous (z d e):=by{
classical
have h:∀(c:ae (u K (r+1))),(c.map V).prod.IsHomogeneous c.length:=by{
intro c;induction c with
| nil=>exact b5 _ (1:K)
| cons a c i=>{
simp only[a9,ho,ct];convert (bZ a).mul i using 1;omega}}
exact h (d.filter (λj=>decide (j ∉ e)))}
lemma eo {r:ℕ} (d:ae (u K (r+1))) (c:aj K (u K (r+1))):∀h∈(aK d c).support,h (o r)<=z d c:=by{intro h i;have e:=gr d c (ar.mp i);rw[bf,bp _ _ (λ_=>rfl),bO] at e;simp only[ez,du,ci] at e;omega}
end
lemma fW {K:Type*} [bb K] {r:ℕ} (y:ae (u K (r+1))):∃j:K,j≠0/\aN (z y (D K r)) (aK y (D K r))=C j:=by{
classical
have N:∀e:u K (r+1),aN 1 (V e)=C (e (o r)):=by{
intro e;ext α;rw[bD];simp only[V,fQ,c7,coeff_X,coeff_C];rw[bO];have Q:∑c:Fin r,e c.castSucc*(if bn c.castSucc 1=ax.symm (bv (λd=>α d) 1) then (1:K) else 0)=0:=bo λc _=>by{
have Y:bn c.castSucc (1:ℕ)≠ax.symm (bv (λd=>α d) 1):=by intro i;have:=au (λk:Fin (r+1)→₀ℕ=>k (o r)) i;simp[cs (aO c).symm] at this
simp[Y]}
rw[Q,aQ];have A:bn (o r) (1:ℕ)=ax.symm (bv (λd=>α d) 1) ↔ 0=α:=by{
constructor
{intro i;ext c;have:=au (λk:Fin (r+1)→₀ℕ=>k c.castSucc) i;simp[cs (aO c)] at this;exact this}
{intro i;have:α=0:=i.symm;subst this;ext d;refine av (by simp) (λc=>by simp[cs (aO c)]) d}}
simp[A]}
have J:∀(h:ae (u K (r+1))),(∀e∈h,e ∉ D K r)->∃j:K,j≠0/\aN h.length (h.map V).prod=C j:=by{
intro h;induction h with
| nil=>{
intro _;refine⟨1,one_ne_zero,?_⟩;ext α;rw[bD];simp only[ic,nM,List.length_nil,coeff_one,coeff_C];have A:(0:Fin (r+1)→₀ℕ)=ax.symm (bv (λd=>α d) 0) ↔ 0=α:=by{
constructor
{intro i;ext c;have:=au (λk:Fin (r+1)→₀ℕ=>k c.castSucc) i;simpa using this}
{intro i;subst i;ext d;refine av (by simp) (λc=>by simp) d}}
simp[A]}
| cons a h W=>{
intro H;obtain⟨j,S,L⟩:=W λe F=>H e (kk a F);have P:a (o r)≠0:=H a (kB ..);refine⟨a (o r)*j,ij P S,?_⟩;simp only[ct,a9,ho];rw[show h.length+1=1+h.length by omega];have M:∀n∈(V a).support,n (o r)<=1:=λn G=>by have:=bZ a (ar.mp G);rw[bf,bp _ _ (λ_=>rfl),bO] at this;simp at this;omega
have U:∀n∈(h.map V).prod.support,n (o r)<=h.length:=λn G=>by{
have E:∀x:ae (u K (r+1)),(x.map V).prod.IsHomogeneous x.length:=λx=>by{
induction x with
| nil=>exact b5 _ (1:K)
| cons T Z O=>{
simp only[a9,ho,ct];convert (bZ T).mul O using 1;omega}}
have E:=E h;have:=E (ar.mp G);rw[bf,bp _ _ (λ_=>rfl),bO] at this;simp only[ez,du,ci] at this;omega}
rw[en M U,N a,L,aL]}}
exact J (y.filter (λe=>decide (e ∉ D K r))) λe F=>cf (co.mp F).2}
lemma bw {K:Type*} [aa K] {r:ℕ} (c:u K r≃ₗ[K] u K r) (e:ae (u K r)) (d:aj K (u K r)):z (e.map (q c)) (d.map (q c))=z e d:=by{
induction e with
| nil=>simp[bS]
| cons a e j=>{
rw[a9,aI,aI,j];have i:c a∈d.map (q c) ↔ a∈d:=⟨λ⟨o,n,k⟩=>c.injective k ▸ n,λh=>⟨a,h,rfl⟩⟩
by_cases h:a∈d<;>simp[h,i.mpr,show c a ∉ d.map (q c) ↔ a ∉ d from not_congr i]}}
section
variable {K:Type*} [bb K]
lemma ex {r w e m:ℕ}
 {h:ae (u K (r+1))} (E:z h (D K r)=m+1)
 {j:W K (r+1)} (y:j∈Y h w e):
 ∀d c,c∈(j d).support->c (o r)<=m:=by{
intro d c n;have k:=aR h (w-e) (y.2.1 d);have i:=bx h (w-e) (D K r) (y.2.1 d);rw[show r+1-U K ↥(D K r)=1 by rw[bR];exact hO r 1,E] at i;rw[cy] at i
by_cases F:w-e< m
{have x:=k (ar.mp n);rw[bf,bp _ _ (λ_=>by simp)] at x;have:c (o r)<=∑A,c A:=dA (λ_ _=>ch _) (aB _);simp only[ez,du,ci] at x;omega}
{have:=gY k i c n;omega}}
lemma fB {r:ℕ} (e:ae (u K (r+1))) (bt:∀k∈e,k≠0) (j h:ℕ) (α:W K r) (H:α∈Y (ab e) j h):let m:=z e (D K r);let d:W K (r+1):=O (aK e (D K r)) (P α)
 ca h d/\(j+m<h->d=0)/\(∀I,I.card=h->(d I).IsHomogeneous (j+m-h))/\(∀I,∀F∈(d I).support,F (o r)<=m)/\(∀c:aj K (u K (r+1)),U K c+1=r+1->c≠D K r->∀I,aq c (j+m-h+1-z e c) (d I))/\(∃T:K,T≠0/\aC m d=T•α/\ai m d=0):=by{
classical
intro m d;have az:ca h d:=λI ay=>by simp[d,O,d7 H.1 I ay]
have aV:j+m<h->d=0:=λaU=>by funext I;simp[d,O,H.2.2 (by omega),P]
have aN:∀I,I.card=h->(d I).IsHomogeneous (j+m-h):=by{
intro I ay;simp only[d,O,P];split_ifs
{simp[a1]}
{
have a4:=gr e (D K r);have aJ:=dn (aR _ _ (H.2.1 (af.filter λE:Fin r=>E.castSucc∈I)));have aD:=a4.mul aJ
by_cases a2:h<=j
{convert aD using 2;omega}
{rw[H.2.2 (by omega),aM,bH,ag];exact a1 _ _ _}}}
have a6:∀I,∀F∈(d I).support,F (o r)<=m:=by{
intro I F G;simp only[d,O,P] at G;split_ifs at G
{simp at G}
{obtain⟨aZ,bj,aE,ba,rfl⟩:=c9.mp (db _ _ G);simp only[dq];rw[cC _ aE ba,aW];exact eo e (D K r) aZ bj}}
have aT:∀c:aj K (u K (r+1)),U K c+1=r+1->c≠D K r->∀I,aq c (j+m-h+1-z e c) (d I):=by{
intro c bn a0 I
by_cases bf:I.card=h
{
by_cases aU:h<=j
{
simp only[d,O,P];split_ifs with hl
{rw[ag];exact ap _}
{
let i:aj K (u K r):=(c ⊓ D K r).comap (A r);have au:i.map (A r)=c ⊓ D K r:=by{
ext N;simp only[b0,e4,i];constructor
{rintro⟨bo,J,rfl⟩;exact J}
{
rintro⟨aL,ax⟩;have Q:A r (S r N)=N:=by ext ad;refine av (by simpa[A] using ax.symm) (λE=>by simp[A,S]) ad
exact⟨S r N,by change A r (S r N)∈c ⊓ D K r;rw[Q];exact⟨aL,ax⟩,Q⟩}}
have bq:U K i+1=r:=by{
have aS:c ⊔ D K r=⊤:=by{
by_contra aP;have a2:U K ↥(c ⊔ D K r)<=r:=by have:=fT (hg.mpr aP);rw[bF,a5] at this;omega
have bl:U K c<=U K ↥(c ⊔ D K r):=d6 eg;have a3:c=c ⊔ D K r:=dy eg (by omega);have bk:D K r=c ⊔ D K r:=dy dG (by rw[bR];omega);exact a0 (a3.trans bk.symm)}
have aO:=df c (D K r);rw[aS,bF,a5,bR] at aO;have aX:dp (A (K:=K) r):=λN bu be=>by ext E;have:=ao be E.castSucc;simpa[A] using this
have bm:U K i=U K ↥(c ⊓ D K r):=by rw[<-au];exact(cu aX i).symm
omega}
have aA:=bx (ab e) (j-h) i (H.2.1 (af.filter λE:Fin r=>E.castSucc∈I));rw[show r-U K i=1 by omega] at aA;let ar:=((e.filter (λk=>decide (k ∉ D K r))).filter (λk=>decide (k∈c))).length;have a7:∀(n:ae (u K (r+1))),z n (D K r)+z (ab n) i=z n c+((n.filter (λk=>decide (k ∉ D K r))).filter (λk=>decide (k∈c))).length:=by{
intro n;induction n with
| nil=>simp[bS,ab]
| cons a n Z=>{
by_cases x:a∈D K r
{
have aB:a∈c ↔ S r a∈i:=by{
have Q:A r (S r a)=a:=by ext ad;refine av (by simpa[A] using x.symm) (λE=>by simp[A,S]) ad
change a∈c ↔ A r (S r a)∈c ⊓ D K r;rw[Q];exact⟨λM=>⟨M,x⟩,λM=>M.1⟩}
have am:ab (a::n)=S r a::ab n:=by simp[ab,x]
rw[am,aI,aI,aI,aw x,aQ];simp only[br,x,f4,c3,cx,↓reduceIte]
by_cases y:a∈c
{have J:S r a∈i:=aB.mp y;simp only[y,J,↓reduceIte,aQ];exact Z}
{have J:S r a ∉ i:=λM=>y (aB.mpr M);simp only[y,J,↓reduceIte];omega}}
{
have am:ab (a::n)=ab n:=by simp[ab,x]
rw[am,aI,aI,al x];simp only[br,x,h4,dO,↓reduceIte]
by_cases y:a∈c
{simp only[y,dO,↓reduceIte,ct,aQ];omega}
{simp only[y,c3,cx,↓reduceIte];omega}}}}
have a8:aq c ar (aK e (D K r)):=by{
have aG:∀(L:ae (u K (r+1))),aq c (L.filter (λk=>decide (k∈c))).length (L.map V).prod:=by{
intro L;induction L with
| nil=>simp[dv]
| cons a L Z=>{
simp only[a9,ho,br]
by_cases ak:a∈c
{simp only[ak,dO,↓reduceIte,ct];exact bd c (by omega) (eh c (gD ak) Z)}
{simp only[ak,c3,cx,↓reduceIte];exact bh c _ Z}}}
exact aG _}
have aH:=fj c i (au.symm ▸ fc) aA;have bg:=eh c a8 aH;have ah:=a7 e;have aF:j+m-h+1-z e c<=ar+(j-h+1-z (ab e) i):=by have bv:m=z e (D K r):=rfl;have bp:m+z (ab e) i=z e c+ar:=ah;omega
exact bd c aF bg}}
{have x:α=0:=H.2.2 (by omega);rw[show d I=0 by simp[d,x,O,P]];exact ap _}}
{rw[az I bf];simp[aq]}}
obtain⟨T,bc,ah⟩:=fW e;refine⟨az,aV,aN,a6,aT,T,bc,?_,?_⟩
{
funext I;simp only[aC,d,O,fb,bi,bs];rw[show m=m+0 by omega,
 en (eo e (D K r)) (λF G=>by rw[cC _ F G]),
 ah,eZ];simp}
{funext I;simp only[ai,d,O,P,cD,↓reduceIte,ag,aY,aM]}}
lemma iu {r:ℕ} (e:ae (u K (r+1))) (aH:∀a2∈e,a2≠0) (v:u K (r+1)) (a5:v≠0) (w j:ℕ)
 {x:W K (r+1)} (E:x∈Y (v::e) w j) (a3:∀(d:aj K (u K (r+1))) (S:U K d+1=r+1) (G:v ∉ d),∃(c:u K (r+1)≃ₗ[K] u K (r+1)),d.map (q c)=D K r/\c v=Z (o r) 1/\aC (z e d) (Q (q c) x)=0/\ai (z e d) (Q (q c) x)=0):
 x∈Y e w j:=by{
classical
rw[bL e aH];refine⟨E.1,E.2.2,λI a6=>⟨aR _ _ (E.2.1 I),λd S=>?_⟩⟩
by_cases G:v∈d
{have N:=bx (v::e) (w-j) d (E.2.1 I);rw[show r+1-U K d=1 by omega,aI,aw G,aQ] at N;exact N}
{
obtain⟨c,V,aE,a0,ak⟩:=a3 d S G;let y:=Q (q c) x;have J:y∈Y (c v::e.map (q c)) w j:=by simpa[y] using bW (q c) c.surjective (v::e) w j E
have aA:z (e.map (q c)) (D K r)=z e d:=by rw[<-V];exact bw c e d
have aU:∀h,h.card=j->aq (D K r) (w-j+1-z e d) (y h):=by{
intro h a4;have aT:=aR _ _ (J.2.1 h);have aZ:z (c v::e.map (q c)) (D K r)=z e d+1:=by rw[aI,al (by rw[aE];simp[az]),aA];omega
have aW:=ex aZ J h;have a1:aN (z e d) (y h)=0:=by{
let n:an (Fin r):=af.filter λi:Fin r=>i.castSucc∈h
by_cases ab:o r∈h
{
have F:h=insert (o r) (n.map am):=by{ext k;refine av (by simp[ab]) (λi=>by simp[n,b9,aO]) k}
have A:=ao ak n;simp only[ai,<-F,aM] at A;have ah:(-1:K)^n.card*(-1:K)^n.card=1:=by simp[<-cr,<-cJ,cI]
have:=au (λT=>C ((-1:K)^n.card)*T) A;rw[<-bk,<-aL,ah,bV,bK,ag] at this;exact this}
{
have F:h=n.map am:=by{ext k;refine av (by simp[ab,aO]) (λi=>by simp[n,b9]) k}
exact by simpa only[aC,<-F,aM] using ao a0 n}}
rw[cy];apply (cn _ _ _).mpr;intro k L;have a7:k (o r)<z e d:=by{
refine f9 (aW k L) λaY=>?_;let α:Fin r→₀ℕ:=ax.symm λi=>k i.castSucc;have H:=au (coeff α) a1;rw[bD,eL] at H;have aX:ax.symm (bv (λi=>α i) (z e d))=k:=by ext j;refine av (by simpa using aY.symm) (λi=>by simp[α]) j
rw[aX] at H;exact(ar.mp L) H}
have P:=aT (ar.mp L);rw[bf,bp _ _ (λ_=>by simp),bO] at P;have aD:∑i∈af.filter (λi:Fin (r+1)=>i.val<r),k i=∑i:Fin r,k i.castSucc:=cE (λi aG=>⟨i.val,(ad.mp aG).2⟩) (λ_ _=>aB _) (λa _ b _ aP=>Fin.ext (by simpa using au Fin.val aP)) (λj _=>⟨j.castSucc,by simp[j.2],by ext;rfl⟩) (λ_ _=>rfl);simp at P;rw[aD];omega}
have ay:x=Q (q c.symm) y:=(cY c x).symm;have aS:x I=∑h:an (Fin (r+1)),aF (q c.symm) (y h)*aV (q c.symm) h I:=by rw[ay];simp[Q,O,aJ]
rw[aS];refine bq _ λh _=>?_
by_cases M:h.card=j
{
have A:=b6 (q c.symm) (D K r) _ (aU h M);have aK:(D K r).map (q c.symm)=d:=by rw[<-V];ext T;simp[b0]
rw[aK] at A;rw[bz];exact bh d _ A}
{rw[J.1 h M,bH,cq];exact ap _}}}
end
section
variable {K:Type*} [aa K]
lemma hM {r e:ℕ} (c:aj K (u K r)) {d:W K r} (h:∀I,aq c e (d I)):∀I,aq c (e-1) (M d I):=by{
intro I;simp only[M,N];refine bq _ λi _=>?_;split_ifs
{exact bh c _ (i7 c i (h _))}
{exact ap _}}
lemma it {r e:ℕ} (c:aj K (u K r)) (i:Fin r) {d:W K r} (h:∀I,aq c e (d I)):∀I,aq c e (N i d I):=by{
intro I;simp only[N];split_ifs
{exact bh c _ (h _)}
{exact ap _}}
lemma eI {r m:ℕ} (d c:W K (r+1)):aC m (d-c)=aC m d-aC m c:=by{funext I;simp[aC,kq]}
lemma d3 {r m:ℕ} (d c:W K (r+1)):ai m (d-c)=ai m d-ai m c:=by{funext I;simp[ai,kq,mul_sub]}
lemma jA {r m:ℕ} (p:ac (Fin (r+1)) K) (α:W K r):ai m (N (o r) (O p (P α)))=aC m (O p (P α)):=by{
funext I;have j:o r ∉ I.map am:=by simp[aO]
have c:ah K (o r) (I.map am)=(-1:K)^I.card:=by{
have h:(I.map am).filter (.<o r)=I.map am:=ka.mpr λk e=>by obtain⟨i,_,rfl⟩:=bX.mp e;exact gB i
simp only[ah,h,dh]}
have d:(-1:K)^I.card*(-1:K)^I.card=1:=by simp[<-cr,<-cJ,cI]
simp only[ai,aC,N,cD,↓reduceIte,dX j,c,cO,<-bk,<-aL,d,bV,bK]}
end
section
variable {K:Type*} [bb K]
lemma fV {r m w d:ℕ}
 {i:W K (r+1)}
 (E:∀I,aq (D K r) (w-d+1-m) (i I)) (u:∀I,I.card=d->(i I).IsHomogeneous (w-d)) (A:ca d i):
 aC m i=0:=by{
funext I;simp only[aC,aM]
by_cases x:I.card=d
{
have k:(I.map am).card=d:=by simp[x]
have n:=E (I.map am);rw[cy] at n;have z:=gY (u _ k) n;refine dx λh j=>?_
by_cases F:w-d< m
{have e:=u _ k (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at e;have G:=dA (f:=λc=>h c) (λ_ _=>ch _) (aB (o r));simp only[ez,du,ci] at e;omega}
{
have H:=z h j
by_cases y:m=0
{subst y;have L:=(cn _ _ _).mp n h j;have e:=u _ k (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at e;have J:∑c∈af.filter (λc:Fin (r+1)=>c.val<r),h c<=∑c:Fin (r+1),h c:=gV λ_=>ch _;simp only[ez,du,ci] at e;omega}
{omega}}}
{rw[A _ (by simpa using x),aY]}}
lemma fw {r m w d:ℕ}
 {j:W K (r+1)}
 (x:∀I,aq (D K r) (w-d+1-m) (j I)) (n:∀I,I.card=d->(j I).IsHomogeneous (w-d)) (y:ca d j):
 ai m j=0:=by{
funext I;simp only[ai,aM]
by_cases i:(insert (o r) (I.map am)).card=d
{
have u:=x (insert (o r) (I.map am));rw[cy] at u;have z:=gY (n _ i) u;rw[dx λe k=>?_,ag]
by_cases E:w-d< m
{have h:=n _ i (ar.mp k);rw[bf,bp _ _ (λ_=>by simp)] at h;have H:e (o r)<=∑c:Fin (r+1),e c:=dA (λ_ _=>ch _) (aB (o r));simp only[ez,du,ci] at h;omega}
{
have G:=z e k;by_cases A:m=0
{subst A;have J:=(cn _ _ _).mp u e k;have h:=n _ i (ar.mp k);rw[bf,bp _ _ (λ_=>by simp)] at h;have F:∑c∈af.filter (λc:Fin (r+1)=>c.val<r),e c<=∑c:Fin (r+1),e c:=gV λ_=>ch _;simp only[ez,du,ci] at h;omega}
{omega}}}
{rw[y _ i,aY,ag]}}
lemma kh [cR K] {r:ℕ} (c:ae (u K (r+1))) (de:∀aH∈c,aH≠0) (v:u K (r+1)) (dz:v≠0) (w h:ℕ) (dv:∀(e:aj K (u K (r+1))) (aZ:U K e+1=r+1) (a5:v ∉ e) (d:u K (r+1)≃ₗ[K] u K (r+1)),e.map (q d)=D K r->d v=Z (o r) 1->(z c e<=w->¬HasCohom (ab (c.map (q d))) (w-z c e) h)/\(1<=h->z c e+1<=w->¬HasCohom (ab (c.map (q d))) (w-z c e-1) (h-1)))
 {bl:W K (r+1)} (dI:bl∈Y (v::c) w h) (dW:M bl∈Y c w (h+1)):
 ∃ec∈Y c w h,∃V∈Y (v::c) w (h-1),ec=bl-M V/\(h=0->V=0):=by{
classical
let cF:an (aj K (u K (r+1))):=
 af.filter λe=>U K e+1=r+1/\v ∉ e
let ef (a0:an (aj K (u K (r+1)))) (F:W K (r+1)):Prop:=
 ∀e∈a0,∀(aZ:U K e+1=r+1) (a5:v ∉ e),∃d:u K (r+1)≃ₗ[K] u K (r+1),e.map (q d)=D K r/\d v=Z (o r) 1/\aC (z c e) (Q (q d) F)=0/\ai (z c e) (Q (q d) F)=0
suffices hstep:∀a0 ⊆ cF,∃F∈Y (v::c) w h,ef a0 F/\∃V∈Y (v::c) w (h-1),F=bl-M V/\(h=0->V=0) by{
obtain⟨F,bo,bD,V,bG,a2,bC⟩:=hstep cF (Finset.Subset.refl _);exact⟨F,iu c de v dz w h bo λe aZ a5=>
 bD e (ad.mpr ⟨aB _,aZ,a5⟩) aZ a5,
 V,bG,a2,bC⟩}
intro a0;induction a0 using b3 with
| empty=>{
intro _;exact⟨bl,dI,λ_ aP=>(hX _ aP).elim,0,ap _,by simp[a7],λ_=>rfl⟩}
| insert e a0 ed ee=>{
intro bZ;obtain⟨F,bo,bD,V,bG,a2,bC⟩:=ee λbt bc=>bZ (ew bc);obtain⟨_,aZ,a5⟩:=ad.mp (bZ (cD e a0));obtain⟨d,be,a8⟩:=e0 e aZ v a5;let k:=c.map (q d);have cf:∀aH∈k,aH≠0:=by intro aH cs ah;obtain⟨bt,bc,rfl⟩:=ba.mp cs;exact de bt bc (d.injective (by simpa using ah))
have bT:∀aH∈d v::k,aH≠0:=by{
intro aH cs;rcases c1.mp cs with rfl | dQ
{rw[a8];intro ah;have:=ao ah (o r);simp at this}
{exact cf aH dQ}}
have aT:z k (D K r)=z c e:=by rw[<-be];exact bw d c e
have aU:z (d v::k) (D K r)=z c e+1:=by rw[aI,al (by rw[a8];simp[az]),aT];omega
have d7:ab (d v::k)=ab k:=by simp[ab,show d v ∉ D K r by rw[a8];simp[az]]
let A:=Q (q d) F;have S:A∈Y (d v::k) w h:=by simpa[A,k] using bW (q d) d.surjective (v::c) w h bo
have dn:M F=M bl:=by{
by_cases bH:h=0
{subst bH;rw[a2,bC rfl,a7,cB]}
{rw[a2,cA,d4,cB]}}
have bm:M A∈Y k w (h+1):=by rw[show M A=Q (q d) (M F) from cj (q d) F,dn];exact bW (q d) d.surjective c w (h+1) dW
have cC:=ex aU S;have cg:=jU (d v::k) bT aU S;have br:=iF (d v::k) bT aU S;rw[d7] at cg br;have cw:M (aC (z c e) A)=0:=by{rw[<-f5 A cC];exact fV (λy=>by have:=bx k (w-(h+1)) (D K r) (bm.2.1 y);rwa[show r+1-U K ↥(D K r)=1 by rw[bR];exact hO r 1,aT] at this) (λy _=>aR _ _ (bm.2.1 y)) bm.1}
have cU:M (ai (z c e) A)=0:=by{have aP:=gH A cC;have ah:ai (z c e) (M A)=0:=fw (λy=>by have:=bx k (w-(h+1)) (D K r) (bm.2.1 y);rwa[show r+1-U K ↥(D K r)=1 by rw[bR];exact hO r 1,aT] at this) (λy _=>aR _ _ (bm.2.1 y)) bm.1;rw[ah] at aP;exact eU.mp aP.symm}
obtain⟨cL,cM⟩:=dv e aZ a5 d be a8
by_cases er:w<z c e
{
have bB:aC (z c e) A=0:=by{
funext I;simp only[aC,aM]
by_cases bv:(I.map am).card=h
{
by_cases bF:w<h
{rw[S.2.2 bF,aM,aY]}
{exact dT (aR _ _ (S.2.1 _)) (by omega)}}
{rw[S.1 _ bv,aY]}}
have T:ai (z c e) A=0:=by{
funext I;simp only[ai,aM]
by_cases bv:(insert (o r) (I.map am)).card=h
{
by_cases bF:w<h
{rw[S.2.2 bF,aM,aY,ag]}
{rw[dT (aR _ _ (S.2.1 _)) (by omega),ag]}}
{rw[S.1 _ bv,aY,ag]}}
refine⟨F,bo,λi ak a4 bM=>?_,V,bG,a2,bC⟩;rcases dC.mp ak with rfl | bg
{exact⟨d,be,a8,bB,T⟩}
{exact bD i bg a4 bM}}
have cQ:z c e<=w:=by omega
by_cases bH:h=0
{
subst bH;have bB:aC (z c e) A=0:=by by_contra aF;exact cL cQ ⟨_,cg,cw,by simpa[aS] using aF⟩
have T:ai (z c e) A=0:=by funext I;simp only[ai,aM];rw[S.1 _ (by simp),aY,ag]
refine⟨F,bo,λi ak a4 bM=>?_,V,bG,a2,bC⟩;rcases dC.mp ak with rfl | bg
{exact⟨d,be,a8,bB,T⟩}
{exact bD i bg a4 bM}}
{
have c6:aS (ab k) (w-z c e) h (aC (z c e) A):=by{by_contra aF;exact cL cQ ⟨_,cg,cw,aF⟩}
simp only[aS,bH,↓reduceIte] at c6;obtain⟨av,ei,ej⟩:=c6;obtain⟨dS,cl,c4,dt,c9,a3,dZ,dA,dR⟩:=fB k cf (w-z c e) (h-1) av ei;have eg:O (aK k (D K r)) (P av)∈Y (d v::k) w (h-1):=by{
rw[bL (d v::k) bT];refine⟨dS,?_,λI b7=>⟨?_,λi ak=>?_⟩⟩
{intro dG;rw[show w-z c e+z k (D K r)=w by omega] at cl;exact cl (by omega)}
{
have:=c4 I b7;by_cases dm:z c e<=w
{convert this using 2;omega}
{rw[cl (by omega)];exact a1 _ _ _}}
{
by_cases a6:i=D K r
{
rw[a6];have dN:aq (cp K ((λx:Fin (r+1)=>Z x (1:K)) ''((af.filter λx:Fin (r+1)=>x.val<r):Set (Fin (r+1))))) (w-(h-1)+1-z (d v::k) (D K r)) (O (aK k (D K r)) (P av) I):=by apply (cn _ _ _).mpr;intro J aw;have T:=dt I J aw;have c5:=c4 I b7 (ar.mp aw);rw[bf,bp _ _ (λ_=>by simp),bO] at c5;have cv:∑x∈af.filter (λx:Fin (r+1)=>x.val<r),J x=∑x:Fin r,J x.castSucc:=cE (λx aG=>⟨x.val,(ad.mp aG).2⟩) (λ_ _=>aB _) (λa _ b _ b9=>Fin.ext (by simpa using au Fin.val b9)) (λj _=>⟨j.castSucc,by simp[j.2],by ext;rfl⟩) (λ_ _=>rfl);simp only[ez,du,ci] at c5;rw[cv,aU];rw[aT] at T;omega
exact(show cp K ((λx:Fin (r+1)=>Z x (1:K)) ''((af.filter λx:Fin (r+1)=>x.val<r):Set (Fin (r+1))))=D K r from (cy (K:=K) (r:=r)).symm) ▸ dN}
{
have bj:=c9 i ak a6 I;have dL:z k i<=z (d v::k) i:=by rw[aI];omega
refine bd i ?_ bj;omega}}}
let E:W K (r+1):=a3⁻¹•O (aK k (D K r)) (P av);have dH:∃n∈Y (d v::k) w (h-1),(∀i:aj K (u K (r+1)),U K i+1=r+1->i≠D K r->∀I,aq i (w-(h-1)+1-z k i) (n I))/\aC (z c e) (M n)=0/\ai (z c e) (M n)=ai (z c e) A:=by{
by_cases en:w<z c e+1
{
have ck:ai (z c e) A=0:=by{
funext I;simp only[ai,aM]
by_cases bv:(insert (o r) (I.map am)).card=h
{
by_cases bF:w<h
{rw[S.2.2 bF,aM,aY,ag]}
{rw[dT (aR _ _ (S.2.1 _)) (by omega),ag]}}
{rw[S.1 _ bv,aY,ag]}}
exact⟨0,ap _,λ_ _ _ _=>ap _,by rw[a7];funext I;simp[aC,aY],
 by rw[a7,ck];funext I;simp[ai,aY]⟩}
have cZ:z c e+1<=w:=by omega
by_cases dx:h=1
{
have ck:ai (z c e) A=0:=by{have bE:=cM (by omega) cZ;rw[dx] at bE br;simp only[gN] at bE br;by_contra aF;exact bE ⟨_,br,cU,by simpa[aS] using aF⟩}
exact⟨0,ap _,λ_ _ _ _=>ap _,by rw[a7];funext I;simp[aC,aY],
 by rw[a7,ck];funext I;simp[ai,aY]⟩}
{
have bE:=cM (by omega) cZ;have dc:aS (ab k) (w-z c e-1) (h-1) (-ai (z c e) A):=by by_contra aF;exact bE ⟨_,bP _ br,by rw[cc,cU,bA],aF⟩
simp only[aS,show h-1≠0 by omega,↓reduceIte] at dc;obtain⟨bS,dM,d2⟩:=dc;obtain⟨dF,df,cx,c3,dp,aV,dB,d8,es⟩:=fB k cf (w-z c e-1) (h-2) bS dM;let G:W K (r+1):=O (aK k (D K r)) (P bS);let n:W K (r+1):=aV⁻¹•N (o r) G;have dJ:ca (h-1) n:=λI b7=>by{
simp only[n,bi,N];split_ifs with hl
{
have ep:2<=h:=by omega
have et:=eb.mpr ⟨o r,hl⟩;have:(I.erase (o r)).card≠h-2:=by have:=cS hl;omega
rw[show G (I.erase (o r))=0 from dF _ this,ag,cb]}
{rw[cb]}}
have b8:∀i:aj K (u K (r+1)),U K i+1=r+1->i≠D K r->∀I,aq i (w-(h-1)+1-z k i) (n I):=by intro i ak aF I;rw[show n I=aV⁻¹•N (o r) G I from rfl,bs];refine bh i _ (it i (o r) (λy=>?_) I);refine bd i ?_ (dp i ak aF y);omega
have bX:n∈Y (d v::k) w (h-1):=by{
rw[bL (d v::k) bT];refine⟨dJ,λdG=>?_,λI b7=>⟨?_,λi ak=>?_⟩⟩
{
funext I;simp only[n,bi,N,aM];split_ifs
{rw[show G=0 from df (by omega),aM,ag,cb]}
{rw[cb]}}
{
rw[show n I=C aV⁻¹*N (o r) G I by simp[n,bs,<-ds]];simp only[N];split_ifs with hl
{
have ch:(I.erase (o r)).card=h-2:=by have:=cS hl;omega
have aP:=cx _ ch
by_cases dm:z c e+1<=w
{convert (b5 _ _).mul ((b5 _ _).mul aP) using 2;omega}
{have dX:G=0:=df (by omega);simp[dX,a1]}}
{rw[ag];exact a1 _ _ _}}
{
by_cases a6:i=D K r
{
rw[a6,cy];apply (cn _ _ _).mpr;intro J aw;rw[show n I=C aV⁻¹*N (o r) G I by simp[n,bs,<-ds]] at aw;simp only[N] at aw;split_ifs at aw with hl
{
have ch:(I.erase (o r)).card=h-2:=by have:=cS hl;omega
have cP:∀(a:K) (cm:ac (Fin (r+1)) K) (ce:Fin (r+1)→₀ℕ),ce∈(C a*cm).support->ce∈cm.support:=λa cm ce c8=>by rw[ar,c7] at c8;exact ar.mpr (λah=>c8 (by rw[ah,ag]))
have cG:J∈(G (I.erase (o r))).support:=cP _ _ _ (cP _ _ _ aw);have dw:=c3 _ J cG;have dg:=cx _ ch (ar.mp cG);rw[bf,bp _ _ (λ_=>by simp),bO] at dg;have cv:∑x∈af.filter (λx:Fin (r+1)=>x.val<r),J x=∑x:Fin r,J x.castSucc:=cE (λx aG=>⟨x.val,(ad.mp aG).2⟩) (λ_ _=>aB _) (λa _ b _ b9=>Fin.ext (by simpa using au Fin.val b9)) (λj _=>⟨j.castSucc,by simp[j.2],by ext;rfl⟩) (λ_ _=>rfl);simp only[ez,du,ci] at dg;rw[cv,<-cy,aU];rw[aT] at dw;omega}
{simp at aw}}
{
refine bd i ?_ (b8 i ak a6 I);have dL:z k i<=z (d v::k) i:=by rw[aI];omega
omega}}}
have co:M n=-(aV⁻¹•N (o r) (M G)):=by simp only[n];rw[bU,f8,fg]
refine⟨n,bX,b8,?_,?_⟩
{rw[co];funext I;simp[aC,cz,bi,N,aO,aY]}
{
rw[co];have eo:∀y J,J∈(M G y).support->J (o r)<=z c e:=by{
intro y J aw;simp only[M,N] at aw;obtain⟨x,_,aG⟩:=fm.mp (fN aw);split_ifs at aG
{
have c2:J∈(aA x (G (y.erase x))).support:=by{rw[ar,c7] at aG;exact ar.mpr (λah=>aG (by rw[ah,ag]))}
rw[ar,eK] at c2;have dU:J+bn x 1∈(G (y.erase x)).support:=ar.mpr λah=>c2 (by rw[ah,cq]);have:=c3 _ _ dU;simp only[dq] at this;omega}
{simp at aG}}
have da:G=O (aK k (D K r)) (P bS):=rfl;have ea:ai (z c e) (M n)=-M (ai (z c e) n):=gH n (ex aU bX);rw[<-co,ea];have di:ai (z c e) n=bS:=by{
have ct:ai (z c e) n=aV⁻¹•ai (z c e) (N (o r) G):=by funext I;simp only[n,ai,bi];rw[show aV⁻¹•N (o r) G (insert (o r) (I.map am))=C aV⁻¹*N (o r) G (insert (o r) (I.map am)) by rw[bs,<-ds],cO,bs,<-ds];ring
rw[ct,da,jA,<-da,<-aT,d8,bu,b4 dB,bI]}
rw[di,d2,eX]}}}
obtain⟨n,bX,b8,dD,dy⟩:=dH;let aX:=E+n;have cu:E∈Y (d v::k) w (h-1):=ay _ _ eg;have dE:aX∈Y (d v::k) w (h-1):=aE _ cu bX;have bN:Q (q d.symm) aX∈Y (v::c) w (h-1):=by have:=bW (q d.symm) d.symm.surjective (d v::k) w (h-1) dE;rwa[show (d v::k).map (q d.symm)=v::c by simp[k,a9,b1,cK]] at this
let L:=Q (q d.symm) aX;let ax:=F-M L;have dK:ax∈Y (v::c) w h:=by refine bQ _ bo ?_;have:=c0 bN;rwa[show h-1+1=h by omega] at this
have cN:Q (q d) ax=A-M aX:=by{
have bZ:∀a b:W K (r+1),Q (q d) (a-b)=Q (q d) a-Q (q d) b:=λa b=>by funext y;simp[Q,O,fh,sub_mul,hP]
rw[bZ,<-cj,show Q (q d) L=aX from cY d.symm aX]}
have dl:aC (z c e) (M E)=aC (z c e) A:=by{
rw[f5 E (ex aU cu)];have ct:aC (z c e) E=av:=by{
have:aC (z c e) E=a3⁻¹•aC (z c e) (O (aK k (D K r)) (P av)):=by funext I;simp only[E,aC,bi];rw[show a3⁻¹•O (aK k (D K r)) (P av) (I.map am)=C a3⁻¹*O (aK k (D K r)) (P av) (I.map am) by rw[bs,<-ds],cO,bs,<-ds]
rw[this,<-aT,dA,bu,b4 dZ,bI]}
rw[ct,ej]}
have dh:ai (z c e) (M E)=0:=by{
rw[gH E (ex aU cu)];have:ai (z c e) E=0:=by{
funext I;simp only[E,ai,aM];rw[show (a3⁻¹•O (aK k (D K r)) (P av)) (insert (o r) (I.map am))=C a3⁻¹*O (aK k (D K r)) (P av) (insert (o r) (I.map am)) by rw[bi,bs,<-ds],cO];have T:=ao dR I;simp only[ai,aM] at T;have ek:(-1:K)^I.card*(-1:K)^I.card=1:=by simp[<-cr,<-cJ,cI]
have aD:aN (z k (D K r)) (O (aK k (D K r)) (P av) (insert (o r) (I.map am)))=0:=by have:=au (C ((-1:K)^I.card)*·) T;rwa[<-bk,<-aL,ek,bV,bK,ag] at this
rw[<-aT,aD,ag,ag]}
rw[this,a7,bA]}
have db:∀(a b:W K (r+1)),M (a+b)=M a+M b:=b2;have dO:aC (z c e) (Q (q d) ax)=0:=by{rw[cN,eI,db,show aC (z c e) (M E+M n)=aC (z c e) (M E)+aC (z c e) (M n) from by{funext I;simp[aC,fa]},dl,dD,aW,bJ]}
have d0:ai (z c e) (Q (q d) ax)=0:=by{rw[cN,d3,db,show ai (z c e) (M E+M n)=ai (z c e) (M E)+ai (z c e) (M n) from by{funext I;simp[ai,fa,eC]},dh,dy,aQ,bJ]}
refine⟨ax,dK,λi ak a4 bM=>?_,V+L,aE _ bG bN,by rw[b2];simp[ax,a2];abel,λaP=>(bH aP).elim⟩;rcases dC.mp ak with rfl | bg
{exact⟨d,be,a8,dO,d0⟩}
{
obtain⟨H,dd,d9,eh,dk⟩:=bD i bg a4 bM;have cX:i.map (q d)≠D K r:=by{
rw[<-be];intro a6;apply ed;have:i=e:=by ext bt;have bc:=SetLike.ext_iff.mp a6 (d bt);simp[b0] at bc;exact bc
exact this ▸ bg}
have dY:∀I,aq (i.map (q d)) (w-(h-1)+1-z c i) (aX I):=by{
intro I;have T:aq (i.map (q d)) (w-(h-1)+1-z c i) (E I):=by rw[show E I=a3⁻¹•_ from rfl,bs];refine bh _ _ ?_;have bj:=c9 (i.map (q d)) (by rw[cW];exact a4) cX I;rw[show z k (i.map (q d))=z c i from bw d c i] at bj;exact bd _ (by omega) bj
have aD:aq (i.map (q d)) (w-(h-1)+1-z c i) (n I):=by have bj:=b8 (i.map (q d)) (by rw[cW];exact a4) cX I;rwa[show z k (i.map (q d))=z c i from bw d c i] at bj
exact gd _ T aD}
have dV:∀I,aq i (w-h+1-z c i) (M L I):=by{
by_cases el:w<h
{intro I;have bB:M L=0:=(c0 bN).2.2 (by omega);rw[bB];exact ap _}
have T:=hM (i.map (q d)) dY;intro I;have dj:M L=Q (q d.symm) (M aX):=by simp[L,cj]
rw[dj];simp only[Q,aJ,O];refine bq _ λy _=>?_;have aD:=b6 (q d.symm) (i.map (q d)) _ (T y);have dr:(i.map (q d)).map (q d.symm)=i:=by ext bt;simp[b0]
rw[dr] at aD;rw[bz];exact bh i _ (bd i (by omega) aD)}
have cH:∀I,aq (D K r) (w-h+1-z c i) (Q (q H) (M L) I):=by intro I;simp only[Q,aJ,O];refine bq _ λy _=>?_;have aD:=b6 (q H) i _ (dV y);rw[dd] at aD;rw[bz];exact bh _ _ aD
have bY:Q (q H) (M L)∈Y (H v::c.map (q H)) w h:=by{
have dP:M L∈Y (v::c) w h:=by have:=c0 bN;rwa[show h-1+1=h by omega] at this
simpa using bW (q H) H.surjective (v::c) w h dP}
have d1:aC (z c i) (Q (q H) (M L))=0:=fV cH (λy _=>aR _ _ (bY.2.1 y)) bY.1;have d6:ai (z c i) (Q (q H) (M L))=0:=fw cH (λy _=>aR _ _ (bY.2.1 y)) bY.1;refine⟨H,dd,d9,?_,?_⟩
{
have cd:Q (q H) ax=Q (q H) F-Q (q H) (M L):=by{simp[ax,cT]}
rw[cd,eI,eh,d1,bJ]}
{
have cd:Q (q H) ax=Q (q H) F-Q (q H) (M L):=by{simp[ax,cT]}
rw[cd,d3,dk,d6,bJ]}}}}}
lemma kE [cR K] {r:ℕ} (c:ae (u K (r+1))) (x:∀y∈c,y≠0) (v:u K (r+1)) (E:v≠0) (w d:ℕ) (A:∀(H:aj K (u K (r+1))) (hH:U K H+1=r+1) (hvH:v ∉ H) (e:u K (r+1)≃ₗ[K] u K (r+1)),H.map (q e)=D K r->e v=Z (o r) 1->(z c H<=w->¬HasCohom (ab (c.map (q e))) (w-z c H) d)/\(1<=d->z c H+1<=w->¬HasCohom (ab (c.map (q e))) (w-z c H-1) (d-1)))
 {n:W K (r+1)} (F:n∈Y (v::c) w d) (j:M n=0):
 ∃h∈Y c w d,M h=0/\∃i∈Y (v::c) w (d-1),h=n-M i:=by{
obtain⟨h,J,i,L,k,G⟩:=kh c x v E w d A F (by rw[j];exact ap _);refine⟨h,J,?_,i,L,k⟩
by_cases N:d=0
{rw[k,G N,a7,cB,j]}
{rw[k,cA,j,d4,bJ]}}
lemma h9 [cR K] {r:ℕ} (d:ae (u K (r+1))) (P:∀S∈d,S≠0) (v:u K (r+1)) (G:v≠0) (w e:ℕ) (ad:1<=e) (V:∀(c:aj K (u K (r+1))) (k:U K c+1=r+1) (i:v ∉ c) (h:u K (r+1)≃ₗ[K] u K (r+1)),c.map (q h)=D K r->h v=Z (o r) 1->(z d c<=w->¬HasCohom (ab (d.map (q h))) (w-z d c) (e-1))/\(2<=e->z d c+1<=w->¬HasCohom (ab (d.map (q h))) (w-z d c-1) (e-2)))
 {j:W K (r+1)} (N:j∈Y d w e) (x:aS (v::d) w e j):
 aS d w e j:=by{
simp only[aS,show e≠0 by omega,↓reduceIte] at x ⊢;obtain⟨ag,T,n⟩:=x;have Q:∀(c:aj K (u K (r+1))) (k:U K c+1=r+1) (i:v ∉ c) (h:u K (r+1)≃ₗ[K] u K (r+1)),c.map (q h)=D K r->h v=Z (o r) 1->(z d c<=w->¬HasCohom (ab (d.map (q h))) (w-z d c) (e-1))/\(1<=e-1->z d c+1<=w->¬HasCohom (ab (d.map (q h))) (w-z d c-1) (e-1-1)):=by intro c k i h E A;obtain⟨H,M⟩:=V c k i h E A;exact⟨H,λaf J=>M (by omega) J⟩
obtain⟨O,L,ah,_,y,F⟩:=kh d P v G w (e-1) Q T (by rw[n,show e-1+1=e by omega];exact N);refine⟨O,L,?_⟩
by_cases ai:e=1
{rw[y,F (by omega),a7,cB,n]}
{rw[y,cA,n,d4,cB]}}
end
open scoped Classical
def F {K:Type*} {r:ℕ} (c:ℕ) (d:ae (u K r)):ae (u K r):=d.flatMap (aD c)
lemma kM {K:Type*} {r:ℕ} (c:ℕ):F (K:=K) (r:=r) c []=[]:=rfl
lemma ef {K:Type*} {r:ℕ} (c:ℕ) (a:u K r) (d:ae (u K r)):F c (a::d)=aD c a++F c d:=rfl
section
variable {K:Type*} [aa K]
lemma bT {r s:ℕ} (d:ℕ) (e:u K r→ₗ[K] u K s) (c:ae (u K r)):(F d c).map e=F d (c.map e):=by{
induction c with
| nil=>rfl
| cons a c h=>simp[ef,eH,fn,h]}
lemma bB {r:ℕ} (c e:ae (u K r)) (d:aj K (u K r)):z (c++e) d=z c d+z e d:=by{
induction c with
| nil=>simp[bS]
| cons a i h=>rw[kJ,aI,aI,h];omega}
lemma cN {r:ℕ} (c:ℕ) (a:u K r) (d:aj K (u K r)):z (aD c a) d=if a∈d then 0 else c:=by{
induction c with
| zero=>simp[bS]
| succ c e=>{
rw[hY,aI,e]
by_cases h:a∈d<;>simp[h]<;>omega}}
lemma bc {r:ℕ} (e:ℕ) (c:ae (u K r)) (d:aj K (u K r)):z (F e c) d=e*z c d:=by{
induction c with
| nil=>simp[kM,bS]
| cons a c i=>{
rw[ef,bB,cN,aI,i]
by_cases h:a∈d<;>simp[h,eC]}}
end
lemma aX {K:Type*} [Zero K] {r:ℕ} (j:ℕ) {d:ae (u K r)} (k:∀c∈d,c≠0):∀c∈F j d,c≠0:=by intro c e;obtain⟨v,i,h⟩:=List.mem_flatMap.mp e;rw[dg h];exact k v i
section
variable {K:Type*} [aa K]
lemma fD {r:ℕ} (d c:ae (u K (r+1))):ab (d++c)=ab d++ab c:=by{classical simp[ab,kC,eH]}
lemma fz {r:ℕ} (c:ℕ) (a:u K (r+1)):ab (aD c a)=if a∈D K r then aD c (S r a) else []:=by{
classical
induction c with
| zero=>simp[ab]
| succ c d=>{
rw[hY]
by_cases e:a∈D K r
{simp only[ab,br,e,dO,↓reduceIte,a9] at d ⊢;exact au (S r a::·) d}
{simp only[ab,br,e,c3,cx,↓reduceIte] at d ⊢;exact d}}}
lemma dY {r:ℕ} (d:ℕ) (c:ae (u K (r+1))):ab (F d c)=F d (ab c):=by{
classical
induction c with
| nil=>simp[kM,ab]
| cons a c h=>{
rw[ef,fD,fz,h]
by_cases e:a∈D K r
{simp[ab,e,ef]}
{simp[ab,e]}}}
def aG {r:ℕ} (c:ae (u K r)) (d:aj K (u K r)):ℕ:=by classical exact(c.filter (λv=>decide (v∈d))).length
lemma dW {r:ℕ} (c:ae (u K r)) (d:aj K (u K r)):aG c d+z c d=c.length:=by{
classical
induction c with
| nil=>simp[aG,bS]
| cons a c i=>{
have h:aG (a::c) d=(if a∈d then 1 else 0)+aG c d:=by unfold aG;by_cases e:a∈d<;>simp[e,br,et]
rw[h,aI,ct]
by_cases e:a∈d<;>simp[e]<;>omega}}
lemma iN {r:ℕ} (e:ae (u K r)) (c d:aj K (u K r)):aG e c+aG e d<=aG e (c ⊓ d)+aG e (c ⊔ d):=by{
classical
induction e with
| nil=>simp[aG]
| cons a e o=>{
have x:(if a∈c then 1 else 0)+(if a∈d then 1 else 0)<=(if a∈c ⊓ d then 1 else 0)+(if a∈c ⊔ d then 1 else 0):=by{
by_cases h:a∈c<;>by_cases i:a∈d
{simp[h,i,km.mpr ⟨h,i⟩,gv h]}
{simp[h,i,gv h]}
{simp[h,i,iB i]}
{simp[h,i]}}
have k:∀(j:aj K (u K r)),aG (a::e) j=(if a∈j then 1 else 0)+aG e j:=λj=>by by_cases n:a∈j<;>simp[aG,n,et]
rw[k c,k d,k (c ⊓ d),k (c ⊔ d)];omega}}
lemma er {r:ℕ} (c:u K r≃ₗ[K] u K r) (d:ae (u K r)) (e:aj K (u K r)):aG (d.map (q c)) (e.map (q c))=aG d e:=by{have h:=dW (d.map (q c)) (e.map (q c));have i:=dW d e;rw[h6,bw] at h;omega}
end
section
variable {K:Type*} [bb K]
def ak [cR K] {r:ℕ} (d:ae (u K r)):ℕ:=by classical exact af.sup λc:aj K (u K r)=>2*(r-U K c)-z d c
lemma c2 [cR K] {r:ℕ} (e:ae (u K r)) (d:ℕ):ak e<=d ↔∀c:aj K (u K r),2*(r-U K c)<=d+z e c:=by{
classical
simp only[ak,Finset.sup_le_iff,aB,forall_const];exact forall_congr' λc=>by omega}
lemma c8 [cR K] {r:ℕ} (c:u K r≃ₗ[K] u K r) (d:ae (u K r)):ak (d.map (q c))=ak d:=by{
apply dk
{
rw[c2];intro e;let h:=e.comap (q c);have i:h.map (q c)=e:=iq c.surjective e;have j:U K h=U K e:=by rw[<-i];exact(cW c h).symm
have k:z (d.map (q c)) e=z d h:=by rw[<-i];exact bw c d h
have:=(c2 d (ak d)).mp el h;omega}
{rw[c2];intro e;have k:=bw c d e;have j:=cW c e;have:=(c2 (d.map (q c)) (ak (d.map (q c)))).mp el (e.map (q c));rw[k,j] at this;omega}}
lemma ib [cR K] {r:ℕ} {d e:ae (u K r)} (i:d.Perm e):ak d=ak e:=by{
have h:∀c,z d c=z e c:=λc=>by classical exact(i.filter _).length_eq
apply dk<;>rw[c2]<;>intro c
{rw[h];exact(c2 e (ak e)).mp el c}
{rw[<-h];exact(c2 d (ak d)).mp el c}}
lemma d1 [cR K] {r:ℕ} (c:ae (u K (r+1))):ak (ab c)+2<=ak c+z c (D K r):=by{
have F:2<=ak c+z c (D K r):=by have:=(c2 c (ak c)).mp el (D K r);rw[bR] at this;omega
have:ak (ab c)<=ak c+z c (D K r)-2:=by{
rw[c2];intro d;let e:=d.map (A r);have o:dp (A (K:=K) r):=λx y j=>by ext n;have:=ao j n.castSucc;simpa[A] using this
have i:U K e=U K d:=cu o d;have E:U K d<=r:=by have:=dz d;rwa[a5] at this
have h:=fZ c d;have k:=(c2 c (ak c)).mp el e;change z (ab c) d+z c (D K r)=z c e at h;rw[i,<-h] at k;omega}
omega}
lemma jk [cR K] {r:ℕ} (i:ae (u K (r+1))):let k:ae (u K r):=(i.map (S r)).filter (λw=>decide (w≠0))
 ak k<=ak i:=by{
classical
intro k;rw[c2];intro d;let π:=S (K:=K) r;let c:=d.comap π;have A:gC π:=λh=>⟨bv h 0,by ext T;simp[π,S]⟩;have E:U K (cg π)=1:=by have n:=eu π;rw[gw.mpr A,bF,a5,a5] at n;omega
have O:U K c=U K d+1:=by{
have n:=eu (π.domRestrict c);have N:e7 (π.domRestrict c)=d:=by ext h;simp only[hV,iv,Subtype.exists];exact⟨λ⟨e,x,M⟩=>M ▸ x,λL=>by obtain⟨e,rfl⟩:=A h;exact⟨e,L,rfl⟩⟩
have H:cg π<=c:=λe x=>by change π e∈d;rw[fo.mp x];exact ap d
have D:U K (cg (π.domRestrict c))=1:=by have F:cg (π.domRestrict c)≃ₗ[K] cg π:={toFun:=λe=>⟨e.1.1,e.2⟩,invFun:=λh=>⟨⟨h.1,H h.2⟩,h.2⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl};rw[F.finrank_eq,E]
rw[N,D] at n;omega}
have P:z k d=z i c:=by{
have G:∀j:ae (u K (r+1)),z ((j.map π).filter (λw=>decide (w≠0))) d=z j c:=λj=>by{
induction j with
| nil=>simp[bS]
| cons a j y=>{
rw[a9,br,aI]
by_cases o:π a=0
{
have J:a∈c:=by change π a∈d;rw[o];exact ap d
rw[al (by simp[o]),aw J,aQ];exact y}
{rw[aw (by simp[o]),aI,y];have:a∈c ↔ π a∈d:=Iff.rfl;simp[this]}}}
exact G i}
have Q:=(c2 i (ak i)).mp el c;omega}
lemma kd [cR K] {r:ℕ} (v:u K r) (c:ae (u K r)):ak c<=ak (v::c)+1:=by{rw[c2];intro e;have d:=(c2 (v::c) (ak (v::c))).mp el e;rw[aI] at d;by_cases h:v∈e<;>simp[h] at d<;>omega}
lemma mE [cR K] {r:ℕ} (d:ae (u K r)):ak (Z (o r) (1:K)::d.map (A r))=ak d+1:=by{
let v:u K (r+1):=Z (o r) 1;let i:=v::d.map (A r);have H:∀c:aj K (u K (r+1)),z (d.map (A r)) c=z d (c.comap (A r)):=by{
intro c;induction d with
| nil=>simp[bS]
| cons a h j=>rw[a9,aI,aI,j];rfl}
have P:dp (A (K:=K) r):=λk aB N=>by ext x;have:=ao N x.castSucc;simpa[A] using this
apply dk
{
rw[c2];intro c;let e:=c.comap (A r);have W:e.map (A r)=c ⊓ D K r:=by{
ext k;simp only[b0,e4,km,e];constructor
{rintro⟨ar,T,rfl⟩;exact⟨T,by simp[az,A]⟩}
{
rintro⟨am,M⟩;have n:A r (S r k)=k:=by ext Q;refine av (by simpa[A] using M.symm) (λx=>by simp[A,S]) Q
exact⟨S r k,by rwa[n],n⟩}}
have ag:U K e=U K ↥(c ⊓ D K r):=by rw[<-W];exact(cu P e).symm
have J:=df c (D K r);rw[bR] at J;have aq:U K ↥(c ⊔ D K r)<=r+1:=by have:=dz (c ⊔ D K r);rwa[a5] at this
have ap:=(c2 d (ak d)).mp el e;rw[aI,H]
by_cases E:c<=D K r
{
have F:v ∉ c:=λV=>by{have:=E V;simp[v,az] at this}
have ay:U K e=U K c:=by rw[ag,inf_of_le_left E]
have O:U K e<=r:=by have:=dz e;rwa[a5] at this
change 2*(r+1-U K c)<=ak d+1+((if v∈c then 0 else 1)+z d e);rw[al F];omega}
{
have ax:r<=U K ↥(c ⊔ D K r):=by{have G:U K ↥(D K r)<=U K ↥(c ⊔ D K r):=d6 dG;rw[bR] at G;exact G}
have au:r<U K ↥(c ⊔ D K r):=by by_contra aA;have n:D K r=c ⊔ D K r:=dy dG (by rw[bR];omega);exact E (n ▸ eg)
have ai:U K c=U K e+1:=by omega
have O:U K e<=r:=by have:=dz e;rwa[a5] at this
change 2*(r+1-U K c)<=ak d+1+((if v∈c then 0 else 1)+z d e)
by_cases F:v∈c<;>simp[F]<;>omega}}
{
have y:=d1 i;have af:ab i=d:=by{
classical
have ah:v ∉ D K r:=by simp[v,az]
simp only[i,ab,br,ah,c3,cx,↓reduceIte];clear y H
induction d with
| nil=>simp
| cons a h j=>{
have Y:A r a∈D K r:=by simp[az,A]
have L:S r (A r a)=a:=by ext x;simp[S,A]
simp[Y,L,j]}}
have ad:z i (D K r)=1:=by{
rw[aI,al (by simp[v,az])];have:∀h:ae (u K r),z (h.map (A r)) (D K r)=0:=by{
intro h;induction h with
| nil=>simp[bS]
| cons a h j=>rw[a9,aI,aw (by simp[az,A]),aQ,j]}
rw[this,aW]}
rw[af,ad] at y;change ak d+2<=ak i+1 at y;change ak d+1<=ak i;omega}}
def c4 {r:ℕ} (d:ae (u K r)):Prop:=∀c:aj K (u K r),aG d c<=2*U K c
def a0 {r:ℕ} (d:ae (u K r)) (c:aj K (u K r)):Prop:=aG d c=2*U K c
lemma kN {r:ℕ} {e:ae (u K r)} (h:c4 e)
 {d c:aj K (u K r)} (i:a0 e d) (j:a0 e c):
 a0 e (d ⊔ c):=by{have x:=iN e d c;have n:=df d c;have o:=h (d ⊓ c);have k:=h (d ⊔ c);unfold a0 at i j ⊢;omega}
lemma mS {r:ℕ} {e:ae (u K r)} (h:c4 e)
 {d c:aj K (u K r)} (i:a0 e d) (j:a0 e c):
 a0 e (d ⊓ c):=by{have x:=iN e d c;have n:=df d c;have o:=h (d ⊓ c);have k:=h (d ⊔ c);unfold a0 at i j ⊢;omega}
lemma kO {r:ℕ} {d:ae (u K r)} (h:∀c∈d,c≠0):a0 d ⊥:=by{
classical
have:aG d ⊥=0:=by unfold aG;rw[ms,iI];intro c e;simp[h c e]
simp[a0,this]}
def aZ [cR K] {r:ℕ} (c:ae (u K r)):aj K (u K r):=by classical exact(af.filter λd:aj K (u K r)=>a0 c d).sup id
lemma fA [cR K] {r:ℕ}
 {d:ae (u K r)} (n:∀i∈d,i≠0) (z:c4 d):
 a0 d (aZ d):=by{
classical
have k:∀c:an (aj K (u K r)),(∀e∈c,a0 d e)->a0 d (c.sup id):=by{
intro c;induction c using b3 with
| empty=>intro _;simpa using kO n
| insert e c A y=>{
intro h;rw[Finset.sup_insert];exact kN z (h e (cD e c)) (y λj x=>h j (ew x))}}
exact k _ λe o=>cf (by simpa using (ad.mp o).2)}
lemma dE [cR K] {r:ℕ}
 {d:ae (u K r)} {c:aj K (u K r)} (e:a0 d c):
 c<=aZ d:=by{
classical
exact ed (f:=id) (ad.mpr ⟨aB c,e⟩)}
lemma dL [cR K] {r:ℕ}
 {c:ae (u K r)} (h:∀j∈c,j≠0) (i:c4 c):
 ak c=2*r-c.length:=by{
apply dk
{
rw[c2];intro d;have o:=i d;have x:=dW c d;have y:U K d<=r:=by have:=dz d;rwa[a5] at this
omega}
{
have e:=(c2 c (ak c)).mp el ⊥;have k:z c ⊥=c.length:=by{
have:=dW c ⊥;have n:aG c ⊥=0:=by have:=kO h;simpa[a0] using this
omega}
rw[eA,k] at e;omega}}
lemma ll [cR K] {r:ℕ}
 {d:ae (u K r)} (z:∀j∈d,j≠0) (i:c4 d)
 {e:u K r} (y:e ∉ aZ d):
 c4 (e::d):=by{
intro c;have n:aG (e::d) c=(if e∈c then 1 else 0)+aG d c:=by classical by_cases o:e∈c<;>simp[aG,o,et]
rw[n]
by_cases h:e∈c
{simp only[h,↓reduceIte];have x:¬a0 d c:=λk=>y (dE k h);have A:=i c;unfold a0 at x;omega}
{simp[h,i c]}}
lemma jP [cR K] {r:ℕ}
 {c:ae (u K r)} (h:∀d∈c,d≠0) (j:c4 c)
 {e:u K r} (i:e ∉ aZ c):
 ak (e::c)=ak c-1:=by{
have n:e≠0:=λo=>i (o ▸ ap _);have x:∀d∈e::c,d≠0:=by intro d k;rcases c1.mp k with rfl | y;exact n;exact h d y
rw[dL x (ll h j i),dL h j,ct];omega}
lemma hN {r:ℕ}
 {c:ae (u K (r+1))} (j:c4 c):
 c4 (ab c):=by{
intro d;have e:aG (ab c) d=aG c (d.map (A r)):=by{
have x:=dW (ab c) d;have y:=dW c (d.map (A r));have F:=fZ c d;have z:=dW c (D K r);have E:(ab c).length=aG c (D K r):=by classical simp[ab,aG]
omega}
have k:dp (A (K:=K) r):=λo n i=>by ext h;have:=ao i h.castSucc;simpa[A] using this
rw[e,<-cu k d];exact j (d.map (A r))}
lemma gj {r:ℕ}
 {c:ae (u K (r+1))} {d:aj K (u K r)}
 (e:a0 (ab c) d):
 a0 c (d.map (A r)):=by{
have h:aG (ab c) d=aG c (d.map (A r)):=by{
have x:=dW (ab c) d;have y:=dW c (d.map (A r));have F:=fZ c d;have z:=dW c (D K r);have E:(ab c).length=aG c (D K r):=by classical simp[ab,aG]
omega}
have k:dp (A (K:=K) r):=λo n j=>by ext i;have:=ao j i.castSucc;simpa[A] using this
unfold a0 at e ⊢;rw[<-h,cu k d];exact e}
lemma lm [cR K] {r:ℕ}
 {c:ae (u K (r+1))} (Q:∀N∈c,N≠0) (D:c4 c) (H:Z (o r) (1:K) ∉ aZ c):
 let k:ae (u K r):=((c.map (S r)).filter (λw=>decide (w≠0)))
 ak k<ak c:=by{
classical
intro k;have av:ak c=2*(r+1)-c.length:=dL Q D;have au:0<ak c:=by{
have Y:aZ c≠⊤:=λA=>H (A ▸ trivial);have aq:c.length<2*(r+1):=by{
by_contra J;push Not at J;have ai:a0 c ⊤:=by{
have:=D ⊤;have F:aG c ⊤=c.length:=by simp[aG]
rw[F,bF,a5] at this;unfold a0;rw[F,bF,a5];omega}
exact Y (top_le_iff.mp (dE ai))}
omega}
suffices hle:ak k<=ak c-1 by omega
rw[c2];intro e;let π:=S (K:=K) r;let d:=e.comap π;have E:gC π:=λh=>⟨bv h 0,by ext ao;simp[π,S]⟩;have O:U K (cg π)=1:=by have x:=eu π;rw[gw.mpr E,bF,a5,a5] at x;omega
have ar:U K d=U K e+1:=by{
have x:=eu (π.domRestrict d);have af:e7 (π.domRestrict d)=e:=by ext h;simp only[hV,iv,Subtype.exists];exact⟨λ⟨i,n,M⟩=>M ▸ n,λP=>by obtain⟨i,rfl⟩:=E h;exact⟨i,P,rfl⟩⟩
have ah:cg π<=d:=λi n=>by change π i∈e;rw[fo.mp n];exact ap e
have ab:U K (cg (π.domRestrict d))=1:=by have L:cg (π.domRestrict d)≃ₗ[K] cg π:={toFun:=λi=>⟨i.1.1,i.2⟩,invFun:=λh=>⟨⟨h.1,ah h.2⟩,h.2⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl};rw[L.finrank_eq,O]
rw[af,ab] at x;omega}
have V:z k e=z c d:=by{
have W:∀j:ae (u K (r+1)),z ((j.map π).filter (λw=>decide (w≠0))) e=z j d:=λj=>by{
induction j with
| nil=>simp[bS]
| cons a j G=>{
rw[a9,br,aI]
by_cases y:π a=0
{
have ad:a∈d:=by change π a∈e;rw[y];exact ap e
rw[al (by simp[y]),aw ad,aQ];exact G}
{rw[aw (by simp[y]),aI,G];have:a∈d ↔ π a∈e:=Iff.rfl;simp[this]}}}
exact W c}
have ag:Z (o r) (1:K)∈d:=by change S r (Z (o r) 1)∈e;rw[gJ];exact ap e
have T:¬a0 c d:=λA=>H (dE A ag);have ax:=D d;have am:=dW c d;unfold a0 at T;rw[V];omega}
lemma lj [cR K] {r:ℕ}
 {c:ae (u K (r+1))} {h:aj K (u K (r+1))}
 (Y:U K h+1=r+1) (i:u K (r+1)≃ₗ[K] u K (r+1)) (o:h.map (q i)=D K r) (E:ak (ab (c.map (q i)))+2=ak c+z c h):
 ∃e:aj K (u K (r+1)),e<=h/\2*(r+1-U K e)=ak c+z c e:=by{
classical
let k:=c.map (q i);let j:=ab k
by_cases Z:ak j=0
{refine⟨h,el,?_⟩;change ak j+2=ak c+z c h at E;rw[show r+1-U K h=1 by omega];omega}
obtain⟨d,_,H⟩:=l6 (s:=(af:an (aj K (u K r))))
 ⟨⊥,aB _⟩ (λd:aj K (u K r)=>2*(r-U K d)-z j d)
have V:2*(r-U K d)-z j d=ak j:=H.symm;let n:=d.map (A r);let e:=n.comap (q i);have O:e<=h:=λy Q=>by have:i y∈D K r:=jT d Q;rw[<-o] at this;obtain⟨T,P,S⟩:=this;exact i.injective S ▸ P
have F:e.map (q i)=n:=iq i.surjective n;have J:dp (A (K:=K) r):=λy T M=>by ext G;have:=ao M G.castSucc;simpa[A] using this
have x:U K e=U K d:=by rw[<-cW i e,F,cu J d]
have W:U K d<=r:=by have:=dz d;rwa[a5] at this
have ag:z j d+z c h=z c e:=by{
have L:=fZ k d;have ad:z k (D K r)=z c h:=by rw[<-o];exact bw i c h
have ah:z k n=z c e:=by rw[<-F];exact bw i c e
change z j d+z k (D K r)=z k n at L;omega}
have N:=(c2 c (ak c)).mp el e;rw[x] at N;change ak j+2=ak c+z c h at E;exact⟨e,O,by rw[x];omega⟩}
end
section
variable {K:Type*} [aa K]
lemma ks {r:ℕ} (c:Fin r) (v:ℕ)
 {d:Fin r→₀ℕ} (e:d∈(X c^v:ac (Fin r) K).support):
 d=bn c v:=by{rw[hf] at e;by_contra h;exact(ar.mp e) (by rw[dj];exact al (Ne.symm h))}
lemma ir {r:ℕ} (d v:ℕ) (f:ac (Fin r) K):aN d (X (o r)^v*a3 aP f)=if v=d then f else 0:=by{
ext α;rw[bD,hf,coeff_monomial_mul']
by_cases i:v<=d
{
have j:bn (o r) v<=ax.symm (bv (λc=>α c) d):=by{intro e;refine av (by simp[i]) (λc=>by simp[cs (aO c)]) e}
rw[aw j,bK];have n:ax.symm (bv (λc=>α c) d)-bn (o r) v=ax.symm (bv (λc=>α c) (d-v)):=by ext e;refine av (by simp) (λc=>by simp[cs (aO c)]) e
rw[n,<-bD,eZ]
by_cases h:v=d
{subst h;simp}
{simp[h,show d-v≠0 by omega]}}
{have k:¬bn (o r) v<=ax.symm (bv (λc=>α c) d):=λu=>i (by simpa using u (o r));rw[al k,al (show¬(v=d) by omega)];simp}}
def bE {r:ℕ} (w:ℕ) (d B:ℕ->W K r):W K (r+1):=∑c∈hp (w+1),O (X (o r)^c) (P (d c)+N (o r) (P (B c)))
lemma f0 {r:ℕ} (w:ℕ) (d B:ℕ->W K r) (c:ℕ):aC c (bE w d B)=if c<=w then d c else 0:=by{
funext I;simp only[aC,bE,aJ,d2];have h:∀v:ℕ,aN c (O (X (o r)^v) (P (d v)+N (o r) (P (B v))) (I.map am))=if v=c then d v I else 0:=λv=>by{
have j:o r ∉ I.map am:=by simp[aO]
simp only[O,bj,fb,N,j,↓reduceIte,aW];exact ir c v (d v I)}
simp_rw [h]
by_cases e:c<=w
{simp[e,ea.mpr (by omega:c<w+1)]}
{rw[al e];exact bo λv i=>al (by have:=ea.mp i;omega)}}
lemma fC {r:ℕ} (w:ℕ) (i B:ℕ->W K r) (c:ℕ):ai c (bE w i B)=if c<=w then B c else 0:=by{
funext I;simp only[ai,bE,aJ,d2,bt];have n:∀v:ℕ,C ((-1:K)^I.card)*aN c (O (X (o r)^v) (P (i v)+N (o r) (P (B v))) (insert (o r) (I.map am)))=if v=c then B v I else 0:=λv=>by{
have h:o r ∉ I.map am:=by simp[aO]
have z:ah K (o r) (I.map am)=(-1:K)^I.card:=by{
have j:(I.map am).filter (.<o r)=I.map am:=ka.mpr λd u=>by obtain⟨y,_,rfl⟩:=bX.mp u;exact gB y
simp only[ah,j,dh]}
have k:(-1:K)^I.card*(-1:K)^I.card=1:=by simp[<-cr,<-cJ,cI]
simp only[O,bj,P,cD,↓reduceIte,aQ,N,dX h,z,al h];rw[show (af.filter λd:Fin r=>d.castSucc∈Finset.map am I)=I by ext d;simp];rw[show X (o r)^v*(C ((-1:K)^I.card)*a3 aP (B v I))=C ((-1:K)^I.card)*(X (o r)^v*a3 aP (B v I)) by ring,
 cO,<-bk,<-aL,k,bV,bK,ir]}
simp_rw [n]
by_cases e:c<=w
{simp[e,ea.mpr (by omega:c<w+1)]}
{rw[al e];exact bo λv x=>al (by have:=ea.mp x;omega)}}
lemma iO {r w:ℕ} (z B:ℕ->W K r):∀k e,e∈(bE w z B k).support->e (o r)<=w:=by{
intro k e i;simp only[bE,aJ] at i;obtain⟨v,E,j⟩:=fm.mp (fN i);have n:v<=w:=by have:=ea.mp E;omega
simp only[O,bj] at j;obtain⟨D,A,h,x,rfl⟩:=c9.mp (db _ _ j);have y:D (o r)=v:=by simp[ks _ _ A]
have F:h (o r)=0:=by{
rcases dD.mp (eB x) with c | c
{
simp only[P] at c;split_ifs at c
{simp at c}
{exact cC _ h c}}
{
simp only[N] at c;split_ifs at c
{
rw[ar,c7] at c;have d:=ar.mpr λu=>c (by rw[u,ag]);simp only[P] at d;split_ifs at d
{simp at d}
{exact cC _ h d}}
{simp at c}}}
simp only[dq,y,F,aW];exact n}
lemma hK {r:ℕ} (w:ℕ) (h:W K (r+1)) (L:∀i e,e∈(h i).support->e (o r)<=w):h=bE w (λj=>aC j h) (λj=>ai j h):=by{
funext i;ext e
by_cases J:e∈(h i).support
{
have z:e (o r)<=w:=L i e J;let j:=e (o r);let α:Fin r→₀ℕ:=ax.symm λd=>e d.castSucc;have y:ax.symm (bv (λd=>α d) j)=e:=by ext n;refine av (by simp[j]) (λd=>by simp[α]) n
let c:an (Fin r):=af.filter λd:Fin r=>d.castSucc∈i
by_cases x:o r∈i
{
have u:i=insert (o r) (c.map am):=by{ext n;refine av (by simp[x]) (λd=>by simp[c,b9,aO]) n}
have D:=ao (fC w (λv=>aC v h) (λv=>ai v h) j) c;rw[aw z] at D;have k:=au (λH=>(-1:K)^c.card*coeff α H) D;have E:(-1:K)^c.card*(-1:K)^c.card=1:=by simp[<-cr,<-cJ,cI]
simp only[ai,<-u,c7,<-bk,E,bK,bD,y] at k;exact k.symm}
{
have u:i=c.map am:=by{ext n;refine av (by simp[x,aO]) (λd=>by simp[c,b9]) n}
have A:=ao (f0 w (λv=>aC v h) (λv=>ai v h) j) c;rw[aw z] at A;have k:=au (coeff α) A;simp only[aC,<-u,bD,y] at k;exact k.symm}}
{
have G:coeff e (h i)=0:=fG.mp J;rw[G];symm;by_contra F;have M:=ar.mpr F;have z:e (o r)<=w:=iO _ _ i e M;let j:=e (o r);let α:Fin r→₀ℕ:=ax.symm λd=>e d.castSucc;have y:ax.symm (bv (λd=>α d) j)=e:=by ext n;refine av (by simp[j]) (λd=>by simp[α]) n
let c:an (Fin r):=af.filter λd:Fin r=>d.castSucc∈i
by_cases x:o r∈i
{
have u:i=insert (o r) (c.map am):=by{ext n;refine av (by simp[x]) (λd=>by simp[c,b9,aO]) n}
have D:=ao (fC w (λv=>aC v h) (λv=>ai v h) j) c;rw[aw z] at D;have k:=au (λH=>(-1:K)^c.card*coeff α H) D;have E:(-1:K)^c.card*(-1:K)^c.card=1:=by simp[<-cr,<-cJ,cI]
simp only[ai,<-u,c7,<-bk,E,bK,bD,y,G] at k;exact F k}
{
have u:i=c.map am:=by{ext n;refine av (by simp[x,aO]) (λd=>by simp[c,b9]) n}
have A:=ao (f0 w (λv=>aC v h) (λv=>ai v h) j) c;rw[aw z] at A;have k:=au (coeff α) A;simp only[aC,<-u,bD,y,G] at k;exact F k}}}
lemma gx {r:ℕ} (w:ℕ) (e B:ℕ->W K r) (S:e (w+1)=0):M (bE w e B)=bE w (λd=>M (e d)) (λd=>(d+1:K)•e (d+1)-M (B d)):=by{
have ap:=iO (w:=w) e B;have ad:∀y n,n∈(M (bE w e B) y).support->n (o r)<=w:=by{
intro y n G;simp only[M,N] at G;obtain⟨c,_,h⟩:=fm.mp (fN G);split_ifs at h
{rw[ar,c7] at h;have i:coeff n (aA c (bE w e B (y.erase c)))≠0:=λA=>h (by rw[A,ag]);rw[eK] at i;have ak:n+bn c 1∈(bE w e B (y.erase c)).support:=ar.mpr λA=>i (by rw[A,cq]);have:=ap _ _ ak;simp only[dq] at this;omega}
{simp at h}}
rw[hK w (M (bE w e B)) ad];change ∑d∈hp (w+1),_=∑d∈hp (w+1),_;refine aH rfl λd aq=>?_;have E:d<=w:=by have:=ea.mp aq;omega
have av:aC d (M (bE w e B))=M (e d):=by{
have Q:aC d (M (bE w e B))=M (aC d (bE w e B)):=by{
funext I;simp only[aC,M,N,aJ,d2];rw[bO];have D:o r ∉ I.map am:=by simp[aO]
rw[al D,aY,aW];refine aH rfl λc _=>?_
by_cases h:c∈I
{
have x:c.castSucc∈I.map am:=bX.mpr ⟨c,h,rfl⟩;have z:(I.map am).erase c.castSucc=(I.erase c).map am:=by{
ext n;simp only[a2,bX,dK];constructor
{rintro⟨i,k,u,rfl⟩;exact⟨k,⟨λj=>i (j ▸ rfl),u⟩,rfl⟩}
{rintro⟨k,⟨i,u⟩,rfl⟩;exact⟨λj=>i (ck _ j),k,u,rfl⟩}}
have P:ah K c.castSucc ((I.erase c).map am)=ah K c (I.erase c):=by simp only[ah,iY,dh];rfl
simp only[h,x,↓reduceIte,z,P,cO,gn]}
{
have x:c.castSucc ∉ I.map am:=by simp[h,b9]
simp[h,x,aY]}}
rw[Q,f0,aw E]}
have T:ai d (M (bE w e B))=(d+1:K)•e (d+1)-M (B d):=by{
funext I;simp only[ai,M,N,cM,bi,bs,aJ];rw[d2,bO];have D:o r ∉ I.map am:=by simp[aO]
have Y:o r∈insert (o r) (I.map am):=cD _ _;have L:ah K (o r) (I.map am)=(-1:K)^I.card:=by{
have U:(I.map am).filter (.<o r)=I.map am:=ka.mpr λay J=>by obtain⟨c,_,rfl⟩:=bX.mp J;exact gB c
simp only[ah,U,dh]}
have ax:(-1:K)^I.card*(-1:K)^I.card=1:=by simp[<-cr,<-cJ,cI]
simp only[Y,↓reduceIte,dX D,L,cO,jN];rw[eC,<-bk,<-aL,ax,bV,bK];have af:C ((d+1:ℕ):K)*aN (d+1) (bE w e B (I.map am))=C ((d+1:K))*e (d+1) I:=by{
have H:=ao (f0 w e B (d+1)) I;simp only[aC] at H;rw[H]
by_cases F:d+1<=w
{rw[aw F];push_cast;rfl}
{
have O:d=w:=by omega
subst O;rw[al F,S,aM,ag,ag]}}
rw[af,et];have au:C ((-1:K)^I.card)*∑c:Fin r,aN d (if c.castSucc∈insert (o r) (I.map am) then C (ah K c.castSucc ((insert (o r) (I.map am)).erase c.castSucc))*aA c.castSucc (bE w e B ((insert (o r) (I.map am)).erase c.castSucc)) else 0)=-M (B d) I:=by{
have Z:ai d (bE w e B)=B d:=by rw[fC,aw E]
rw[<-Z];simp only[M,N,aJ,bt,<-eE];refine aH rfl λc _=>?_
by_cases h:c∈I
{
have x:c.castSucc∈insert (o r) (I.map am):=ew (bX.mpr ⟨c,h,rfl⟩);have z:(insert (o r) (I.map am)).erase c.castSucc=insert (o r) ((I.erase c).map am):=by{
rw[hJ (aO c).symm];congr 1;ext n;simp only[a2,bX,dK];constructor
{rintro⟨i,k,u,rfl⟩;exact⟨k,⟨λj=>i (j ▸ rfl),u⟩,rfl⟩}
{rintro⟨k,⟨i,u⟩,rfl⟩;exact⟨λj=>i (ck _ j),k,u,rfl⟩}}
have ab:ah K c.castSucc (insert (o r) ((I.erase c).map am))=ah K c (I.erase c):=by simp only[ah,hU,show¬o r<c.castSucc from eY.mpr (k6 _),↓reduceIte,iY,dh];rfl
have V:I.card=(I.erase c).card+1:=(lX h).symm;simp only[h,x,↓reduceIte,z,ab,cO,gn,ai,V,dH,aL,dS,bV];rw[show C ((-1:K)^(I.erase c).card)*(-1)=-(C ((-1:K)^(I.erase c).card)) by ring,eW,show aA c (C ((-1:K)^(I.erase c).card))=0 by simp,cq,aQ];ring}
{
have x:c.castSucc ∉ insert (o r) (I.map am):=by{simp[h,aO,b9]}
simp[h,x,aY]}}
rw[au,dN];congr 1}
dsimp only;rw[av,T]}
end
section
variable {K:Type*} [bb K]
lemma jE {r n:ℕ} (x:aj K (u K r)) (f:ac (Fin (r+1)) K):aq (x.comap (S r)) n f ↔∀h:ℕ,aq x (n-h) (aN h f):=by{
obtain⟨i,F⟩:=jD x;let e:u K (r+1)≃ₗ[K] u K (r+1):=
{
toFun:=λk=>bv (i (S r k)) (k (o r))
invFun:=λD=>bv (i.symm (S r D)) (D (o r))
map_add':=λk D=>by ext j;refine av (by simp) (λc=>by simp[d9,bY]) j
map_smul':=λa k=>by ext j;refine av (by simp) (λc=>by simp[d9,c5]) j
left_inv:=λk=>by{
dsimp only;ext j;refine av (by simp) (λc=>by{
have:S r (bv (i (S r k)) (k (o r)))=i (S r k):=by ext d;simp[S,d9]
simp[this,S,d9]}) j}
right_inv:=λD=>by{
dsimp only;ext j;refine av (by simp) (λc=>by{
have:S r (bv (i.symm (S r D)) (D (o r)))=i.symm (S r D):=by ext d;simp[S,d9]
simp[this,S,d9]}) j}}
let E:an (Fin r):=af.filter λc:Fin r=>c.val<U K x;let z:an (Fin (r+1)):=insert (o r) (E.map am);have W:(x.comap (S r)).map (q e)=cp K ((λc:Fin (r+1)=>Z c (1:K)) ''(z:Set (Fin (r+1)))):=by{
apply dk
{
rintro _ ⟨k,aK,rfl⟩;have ab:i (S r k)∈x.map (q i):=⟨S r k,aK,rfl⟩;rw[F] at ab;have H:e k=A r (i (S r k))+k (o r)•Z (o r) 1:=by ext j;refine av (by simp[e,A]) (λc=>by simp[e,A]) j
change e k∈_;rw[H];refine aE _ ?_ (ay _ _ (cl ⟨o r,by simp[z],rfl⟩));have az:∀T∈cp K ((λc:Fin r=>Z c (1:K)) ''(E:Set (Fin r))),A r T∈cp K ((λc:Fin (r+1)=>Z c (1:K)) ''(z:Set (Fin (r+1)))):=by{
intro T ah;induction ah using dU with
| mem D aD=>{
obtain⟨c,Q,rfl⟩:=aD;have aJ:A r (Z c (1:K):u K r)=Z c.castSucc 1:=by ext j;refine av (by simp[A,b8 (aO c).symm]) (λd=>by simp[A,dr,b9]) j
rw[aJ];exact cl ⟨c.castSucc,by simp[z,Finset.mem_coe.mp Q],rfl⟩}
| zero=>rw[bH];exact ap _
| add _ _ _ _ P aw=>rw[bY];exact aE _ P aw
| smul aY _ _ P=>rw[c5];exact ay _ _ P}
exact az _ ab}
{
refine eR.mpr ?_;rintro _ ⟨j,aQ,rfl⟩;rcases dC.mp aQ with rfl | aT
{refine⟨Z (o r) 1,by change S r _∈x;rw[gJ];exact ap _,?_⟩;ext d;refine av (by simp[e]) (λc=>by simp[e,gJ]) d}
{
obtain⟨c,Q,rfl⟩:=bX.mp aT;have ag:(Z c (1:K):u K r)∈x.map (q i):=by rw[F];exact cl ⟨c,Q,rfl⟩
obtain⟨y,aC,aS⟩:=ag;refine⟨A r y,by change S r (A r y)∈x;simpa[S,A] using aC,?_⟩;ext d;refine av (by simp[e,A]) (λm=>by{
have:S r (A r y)=y:=by ext t;simp[S,A]
simp only[q,e,LinearEquiv.coe_mk,mP,AddHom.coe_mk,d9,this];change ((q i) y) m=_;rw[ao aS m];simp[dr,b9]}) d}}}
have Y:∀h:ℕ,aN h (aF (q e) f)=aF (q i) (aN h f):=by{
intro h;have ai:∀(p:ac (Fin (r+1)) K),aN h (aF (q e) p)=aF (q i) (aN h p):=by{
intro p;have aA:∀d:Fin (r+1)→₀ℕ,aN h (aF (q e) (monomial d (coeff d p)))=aF (q i) (aN h (monomial d (coeff d p))):=λd=>by{
have aW:aF (q e) (monomial d (coeff d p))=X (o r)^d (o r)*a3 aP (aF (q i) (monomial (ax.symm λc=>d c.castSucc) (coeff d p))):=by{
rw[fd,aL,linSubst_C,hC d (fE _) _ (λ_ _=>by simp),mM,aL,bz ((aF (q e)) (∏c:Fin r,_)),<-bk];have aU:aF (q e) (X (o r)^d (o r))=X (o r)^d (o r):=by{
rw[de,linSubst_X];have:e (Z (o r) 1)=Z (o r) 1:=by ext j;refine av (by simp[e]) (λc=>by simp[e,gJ]) j
exact by change V (e (Z (o r) 1))^_=_;rw[this,ec]}
rw[aU,bz (C (coeff d p)),bk];congr 1;rw[fd,aL,linSubst_C,aL,eN,hC _ (fE _) _ (λ_ _=>ej _),eM,eM,eM];congr 1;refine dZ rfl λc _=>?_;rw[de,de,de,linSubst_X,linSubst_X];have ad:e (Z c.castSucc 1)=A r (i (Z c 1)):=by{
ext j;refine av (by simp[e,A,b8 (aO c).symm]) (λm=>by{
have:S r (Z c.castSucc (1:K))=Z c 1:=by ext t;simp[S,dr,b9]
simp[e,A,this]}) j}
change V (e (Z c.castSucc 1))^_=(a3 aP (V (i (Z c 1))))^_;rw[ad];simp only[V,bN,aL,eN,rename_X,A];rw[bO];simp}
rw[aW,ir];have aG:aN h (monomial d (coeff d p))=if d (o r)=h then monomial (ax.symm λc=>d c.castSucc) (coeff d p) else 0:=by{
ext α;rw[bD,dj]
by_cases N:d (o r)=h
{
simp only[N,↓reduceIte,dj];congr 1;ext;constructor
{intro n;ext c;have:=au (λy:Fin (r+1)→₀ℕ=>y c.castSucc) n;simpa using this}
{intro n;ext j;refine av (by simpa using N) (λc=>by have:=au (λy:Fin r→₀ℕ=>y c) n;simpa using this) j}}
{simp only[N,↓reduceIte,eL];exact al λF=>N (by have:=au (λy:Fin (r+1)→₀ℕ=>y (o r)) F;simpa using this)}}
rw[aG];split_ifs<;>simp}
conv_lhs=>rw[ek p,bN,d2]
conv_rhs=>rw[ek p,d2,bN]
exact aH rfl λd _=>aA d}
exact ai f}
constructor
{
intro aV h
have J:=b6 (q e) _ n aV;rw[W] at J;have aI:=(cn z n _).mp J;clear J;have L:aq (x.map (q i)) (n-h) (aF (q i) (aN h f)):=by rw[F];apply (cn _ _ _).mpr;intro α M;rw[<-Y h,ar,bD] at M;have H:=aI _ (ar.mpr M);simp only[z,ce (by simp[aO]:o r ∉ E.map am),nt,dK,hz,gM,d9] at H;change n-h<=∑c∈E,α c;omega
have G:=b6 (q i.symm) _ (n-h) L;rw[gq] at G;have O:(x.map (q i)).map (q i.symm)=x:=by ext k;simp[b0]
rwa[O] at G}
{
intro aR
have J:aq ((x.comap (S r)).map (q e)) n (aF (q e) f):=by{
rw[W];apply (cn z n _).mpr;intro d ak;let h:=d (o r);let α:Fin r→₀ℕ:=ax.symm λc=>d c.castSucc;have aM:ax.symm (bv (λc=>α c) h)=d:=by ext j;refine av (by simp[h]) (λc=>by simp[α]) j
have M:α∈(aF (q i) (aN h f)).support:=by rw[<-Y h,ar,bD,aM];exact ar.mp ak
have L:=b6 (q i) x (n-h) (aR h);rw[F] at L;have aB:=(cn _ _ _).mp L;have H:=aB α M;simp only[z,ce (by simp[aO]:o r ∉ E.map am),nt,dK];have aX:∑c∈E,d c.castSucc=∑c∈E,α c:=aH rfl λc _=>by simp[α]
change n-h<=∑c∈E,α c at H;rw[aX];omega}
have G:=b6 (q e.symm) _ n J;rw[gq] at G;have O:((x.comap (S r)).map (q e)).map (q e.symm)=x.comap (S r):=by ext k;simp[b0]
rwa[O] at G}}
lemma hW {r w d aq:ℕ} (F:ae (u K r)) (bf:∀c∈F,c≠0) (bt:w+1<=aq) (x B:ℕ->W K r) (L:∀c ≤ w,x c∈Y F (w-c) d) (H:∀c ≤ w,B c∈Y F (w-c-1) (d-1)) (T:∀c ≤ w,w<c+1->B c=0) (M:d=0->∀c ≤ w,B c=0):bE w x B∈Y (aD aq (Z (o r) 1)++F.map (A r)) w d:=by{
let ah:=aD aq (Z (o r) 1)++F.map (A r);have a3:∀c∈ah,c≠0:=by{
intro c j;rcases di.mp j with ak | aU
{rw[dg ak];intro az;have:=ao az (o r);simp at this}
{obtain⟨v,a6,rfl⟩:=ba.mp aU;intro az;exact bf v a6 (by ext G;simpa[A] using ao az G.castSucc)}}
have a8:gC (S (K:=K) r):=λE=>⟨bv E 0,by ext G;simp[S]⟩;rw[bL ah a3];have bl:ca d (bE w x B):=by{
intro i aH;simp only[bE,aJ];refine bo λc j=>?_;have e:c<=w:=by have:=ea.mp j;omega
simp only[O,bj];have ar:=d7 (L c e).1 i aH;have aA:N (o r) (P (B c)) i=0:=by{
simp only[N];split_ifs with Q
{
by_cases y:d=0
{simp[M y c e,P]}
{rw[d7 (H c e).1 _ (by rw[cS Q];have:=eb.mpr ⟨o r,Q⟩;omega),ag]}}
{rfl}}
rw[ar,aA,aW,ag]}
have bi:w<d->bE w x B=0:=λbc=>by{
simp only[bE];refine bo λc j=>?_;have e:c<=w:=by have:=ea.mp j;omega
funext i;have aF:B c=0:=if ab:w<c+1 then T c e ab else if y:d=0 then M y c e else (H c e).2.2 (by omega)
simp[O,(L c e).2.2 (by omega),aF,P,N]}
refine⟨bl,bi,λi aH=>⟨?_,λk bu=>?_⟩⟩
{
simp only[bE,aJ];refine IsHomogeneous.sum _ _ _ λc j=>?_;have e:c<=w:=by have:=ea.mp j;omega
simp only[O,bj]
by_cases bc:w<d
{
have aF:B c=0:=if ab:w<c+1 then T c e ab else if y:d=0 then M y c e else (H c e).2.2 (by omega)
simp[(L c e).2.2 (by omega),aF,P,N];exact a1 _ _ _}
{
have bn:(P (x c) i).IsHomogeneous (w-d-c):=by{
by_cases J:w-c<d
{rw[(L c e).2.2 J,show P (0:W K r) i=0 by simp[P]];exact a1 _ _ _}
{
simp only[P];split_ifs
{exact a1 _ _ _}
{exact(show w-c-d=w-d-c by omega) ▸ dn (aR _ _ ((L c e).2.1 _))}}}
have bm:(N (o r) (P (B c)) i).IsHomogeneous (w-d-c):=by{
by_cases J:w<c+1
{simp[T c e J,N,P,a1]}
{
by_cases y:d=0
{simp[M y c e,N,P,a1]}
{
by_cases aZ:w-c-1<d-1
{simp[(H c e).2.2 aZ,N,P,a1]}
{
simp only[N];split_ifs
{
simp only[P];split_ifs
{simp[a1]}
{have:=dn (aR _ _ ((H c e).2.1 (af.filter λD:Fin r=>D.castSucc∈i.erase (o r))));convert (b5 _ _).mul this using 2;omega}}
{exact a1 _ _ _}}}}}
by_cases J:w-c<d
{
have aA:N (o r) (P (B c)) i=0:=by{
by_cases ab:w<c+1
{simp[T c e ab,N,P]}
{
by_cases y:d=0
{simp[M y c e,N,P]}
{simp[(H c e).2.2 (by omega),N,P]}}}
have ar:P (x c) i=0:=by simp[(L c e).2.2 J,P]
rw[ar,aA,aW,ag];exact a1 _ _ _}
{exact(show 1*c+(w-d-c)=w-d by omega) ▸ ((ji K (o r)).pow c).mul (bn.add bm)}}}
{
by_cases aG:Z (o r) (1:K)∈k
{
let h:=k.map (S r);have ad:k=h.comap (S r):=by{
ext D;simp only[e4,b0,h];constructor
{intro ax;exact⟨D,ax,rfl⟩}
{
rintro⟨E,a4,aV⟩;have aT:D=E+(D (o r)-E (o r))•Z (o r) 1:=by{ext m;refine av (by simp) (λG=>by have:=ao aV G;simp[S] at this;simp[this]) m}
rw[aT];exact aE _ a4 (ay _ _ aG)}}
have bw:U K h+1=r:=by{
have aP:U K (cg (S (K:=K) r))=1:=by have au:=eu (S (K:=K) r);rw[gw.mpr a8,bF,a5,a5] at au;omega
have aX:cg (S (K:=K) r)<=k:=λD ax=>by rw[ad];change S r D∈h;rw[fo.mp ax];exact ap h
have au:=eu ((S (K:=K) r).domRestrict k);have bq:e7 ((S (K:=K) r).domRestrict k)=h:=by ext E;simp[hV,h]
have a0:U K (cg ((S (K:=K) r).domRestrict k))=1:=by have br:cg ((S (K:=K) r).domRestrict k)≃ₗ[K] cg (S (K:=K) r):={toFun:=λD=>⟨D.1.1,D.2⟩,invFun:=λE=>⟨⟨E.1,aX E.2⟩,E.2⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl};rw[br.finrank_eq,aP]
rw[bq,a0] at au;omega}
have aM:z ah k=z F h:=by{
rw[bB,cN,aw aG,aQ];have a7:∀V:ae (u K r),z (V.map (A r)) k=z V h:=λV=>by{
induction V with
| nil=>simp[bS]
| cons a V aY=>{
rw[a9,aI,aI,aY];have bp:A r a∈k ↔ a∈h:=by{
rw[ad];change S r (A r a)∈h ↔ a∈h;have:S r (A r a)=a:=by ext G;simp[S,A]
rw[this]}
simp[bp]}}
exact a7 F}
rw[ad,jE];intro c
by_cases j:c<=w
{
let n:an (Fin r):=af.filter λG:Fin r=>G.castSucc∈i
by_cases Q:o r∈i
{
have aB:i=insert (o r) (n.map am):=by{ext m;refine av (by simp[Q]) (λG=>by simp[n,b9,aO]) m}
have ak:=ao (fC w x B c) n;rw[aw j] at ak;have bg:aN c (bE w x B i)=C ((-1:K)^n.card)*B c n:=by{
rw[<-ak,ai,<-aB,<-bk,<-aL];have a2:(-1:K)^n.card*(-1:K)^n.card=1:=by simp[<-cr,<-cJ,cI]
rw[a2,bV,bK]}
rw[bg];refine bh h _ ?_
by_cases J:w<c+1
{rw[T c j J];exact ap _}
{
by_cases y:d=0
{rw[M y c j];exact ap _}
{have:=bx F (w-c-1-(d-1)) h ((H c j).2.1 n);rw[show r-U K h=1 by omega] at this;exact bd h (by rw[<-ad,aM];omega) this}}}
{
have aB:i=n.map am:=by{ext m;refine av (by simp[Q,aO]) (λG=>by simp[n,b9]) m}
have aK:=ao (f0 w x B c) n;rw[aw j] at aK;rw[show aN c (bE w x B i)=x c n by rw[<-aK,aC,<-aB]];have:=bx F (w-c-d) h ((L c j).2.1 n);rw[show r-U K h=1 by omega] at this;exact bd h (by rw[<-ad,aM];omega) this}}
{
have bs:aN c (bE w x B i)=0:=dx λbe aS=>by have:=iO x B i be aS;omega
rw[bs];exact ap _}}
{
have bz:w+1<=z ah k:=by rw[bB,cN,al aG];omega
rw[show w-d+1-z ah k=0 by omega];exact dv k _}}}
lemma iV {r w d ab:ℕ} (n:ae (u K r)) (al:∀c∈n,c≠0) (aV:w+1<=ab)
 {i:W K (r+1)}
 (e:i∈Y (aD ab (Z (o r) 1)++n.map (A r)) w d):(∀k D,D∈(i k).support->D (o r)<=w)/\(∀c ≤ w,aC c i∈Y n (w-c) d)/\(∀c ≤ w,ai c i∈Y n (w-c-1) (d-1))/\(∀c ≤ w,w<c+1->ai c i=0)/\(d=0->∀c ≤ w,ai c i=0):=by{
let Q:=aD ab (Z (o r) 1)++n.map (A r);have aF:∀k D,D∈(i k).support->D (o r)<=w:=λk D aH=>by have ak:=aR Q (w-d) (e.2.1 k) (ar.mp aH);rw[bf,bp _ _ (λ_=>by simp)] at ak;have:=dA (f:=λJ=>D J) (λ_ _=>ch _) (aB (o r));simp at ak;omega
have af:∀(h:aj K (u K r)),U K h+1=r->∀k c,aq h (w-d+1-z n h-c) (aN c (i k)):=by{
intro h N k c;let j:=h.comap (S r);have ao:gC (S (K:=K) r):=λx=>⟨bv x 0,by ext J;simp[S]⟩;have aK:U K (cg (S (K:=K) r))=1:=by have G:=eu (S (K:=K) r);rw[gw.mpr ao,bF,a5,a5] at G;omega
have av:cg (S (K:=K) r)<=j:=λy P=>by change S r y∈h;rw[fo.mp P];exact ap h
have aU:U K j+1=r+1:=by{
have G:=eu ((S (K:=K) r).domRestrict j);have aS:e7 ((S (K:=K) r).domRestrict j)=h:=by ext x;simp only[hV,iv,Subtype.exists];exact⟨λ⟨y,P,aP⟩=>aP ▸ P,λaz=>by obtain⟨y,rfl⟩:=ao x;exact⟨y,az,rfl⟩⟩
have ax:U K (cg ((S (K:=K) r).domRestrict j))=1:=by have aE:cg ((S (K:=K) r).domRestrict j)≃ₗ[K] cg (S (K:=K) r):={toFun:=λy=>⟨y.1.1,y.2⟩,invFun:=λx=>⟨⟨x.1,av x.2⟩,x.2⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl};rw[aE.finrank_eq,aK]
rw[aS,ax] at G;omega}
have aG:z Q j=z n h:=by{
rw[bB,cN,aw (by change S r (Z (o r) 1)∈h;rw[show S r (Z (o r) (1:K))=0 by ext J;simp[S,b8 (aO J)]];exact ap _),aQ];have aL:∀F:ae (u K r),z (F.map (A r)) j=z F h:=λF=>by{
induction F with
| nil=>simp[bS]
| cons a F ay=>{
rw[a9,aI,aI,ay];have:S r (A r a)=a:=by ext J;simp[S,A]
change (if S r (A r a)∈h then 0 else 1)+_=_;rw[this]}}
exact aL n}
have ad:=bx Q (w-d) j (e.2.1 k);rw[show r+1-U K ↥j=1 by omega,aG] at ad;exact(jE h (i k)).mp ad c}
refine⟨aF,λc V=>?_,λc V=>?_,λc V aT=>?_,λH c V=>?_⟩
{
rw[bL n al];refine⟨λI L=>by simp only[aC];rw[e.1 (I.map am) (by simpa using L),aY],
 λaJ=>by{
funext I;simp only[aC,aM]
by_cases M:I.card=d
{
by_cases au:w<d
{rw[e.2.2 au,aM,aY]}
{exact dT (aR _ _ (e.2.1 _)) (by omega)}}
{rw[e.1 _ (by simpa using M),aY]}},
 λI L=>by{
by_cases E:c+d<=w
{
exact⟨by exact(show w-d-c=w-c-d by omega) ▸ gX (m:=c) (aR _ _ (e.2.1 _)),
λh N=>bd h (by omega) (af h N _ c)⟩}
{
have O:aC c i I=0:=by{
by_cases T:w<d
{simp[aC,e.2.2 T,aY]}
{exact dT (aR _ _ (e.2.1 _)) (by omega)}}
rw[O];exact⟨a1 _ _ _,λ_ _=>ap _⟩}}⟩}
{
by_cases H:d=0
{
subst H;have aA:ai c i=0:=by{funext I;simp only[ai,aM];rw[e.1 (insert (o r) (I.map am)) (by simp),aY,ag]}
rw[aA];exact ap _}
{
rw[bL n al];have ah:∀I:an (Fin r),(insert (o r) (I.map am)).card=I.card+1:=λI=>by rw[dJ (by simp[aO]),dh]
refine⟨λI L=>by simp only[ai];rw[e.1 (insert (o r) (I.map am)) (by rw[ah];omega),aY,ag],
 λaJ=>by{
funext I;simp only[ai,aM]
by_cases M:I.card=d-1
{
by_cases E:w<d
{rw[e.2.2 E,aM,aY,ag]}
{rw[dT (aR _ _ (e.2.1 _)) (by omega),ag]}}
{rw[e.1 _ (by rw[ah];omega),aY,ag]}},
 λI L=>by{
by_cases E:c+d<=w
{
exact⟨by{
have G:=(b5 (Fin r) ((-1:K)^I.card)).mul (gX (m:=c) (aR _ _ (e.2.1 (insert (o r) (I.map am)))));exact(show w-d-c=w-c-1-(d-1) by omega) ▸ (by simpa[ai] using G:(ai c i I).IsHomogeneous (w-d-c))},
λh N=>bh h _ (bd h (by omega) (af h N _ c))⟩}
{
have O:ai c i I=0:=by{
simp only[ai]
by_cases T:w<d
{rw[e.2.2 T,aM,aY,ag]}
{rw[dT (aR _ _ (e.2.1 _)) (by omega),ag]}}
rw[O];exact⟨a1 _ _ _,λ_ _=>ap _⟩}}⟩}}
{
funext I;simp only[ai,aM]
by_cases H:d=0
{subst H;rw[e.1 _ (by simp),aY,ag]}
{
by_cases M:(insert (o r) (I.map am)).card=d
{
by_cases E:w<d
{rw[e.2.2 E,aM,aY,ag]}
{rw[dT (aR _ _ (e.2.1 _)) (by omega),ag]}}
{rw[e.1 _ M,aY,ag]}}}
{subst H;funext I;simp only[ai,aM];rw[e.1 (insert (o r) (I.map am)) (by simp),aY,ag]}}
lemma kS {p r w e O:ℕ} [cV (cH p)] (aq:w+1<=O) (h:ae (u (g p) r)) (aI:∀c∈h,c≠0) (af:ℕ) (ad:∀T ar,HasCohom (F (p-2) h) T ar->2*p*ar<=2*T+p*af) (ax:2*w+p*af<2*p*e):¬HasCohom (aD O (Z (o r) 1)++(F (p-2) h).map (A r)) w e:=by{
have ak:=aX (p-2) aI;rintro⟨G,aB,aO,aF⟩;obtain⟨U,aA,ah,aL,a4⟩:=iV (F (p-2) h) ak aq aB;let k:=λc=>aC c G;let B:=λc=>ai c G;have ag:G=bE w k B:=hK w G U;have av:k (w+1)=0:=by funext I;exact dx λaQ aM=>by have:=U _ aQ aM;omega
have S:=gx w k B av;rw[<-ag,aO] at S;have az:∀c ≤ w,M (k c)=0:=λc d=>by have:=au (aC c) S.symm;simp only[f0,aw d] at this;rw[this];funext I;simp[aC,aY]
have am:∀c ≤ w,(c+1:g p)•k (c+1)=M (B c):=λc d=>by{
have:=au (ai c) S.symm;simp only[fC,aw d] at this;have E:ai c (0:W (g p) (r+1))=0:=by funext I;simp[ai,aY]
rw[E] at this;exact jt.mp this}
have a0:1<=e:=by by_contra E;push Not at E;have aR:e=0:=nN.mp E;subst aR;simp at ax
have aE:∀c ≤ w,∃D∈Y (F (p-2) h) (w-c) (e-1),M D=k c/\(1<=c->(c:g p)≠0->(c:g p)•D=B (c-1)):=by{
intro c d
by_cases i:(c:g p)=0
{
have V:aS (F (p-2) h) (w-c) e (k c):=by{by_contra J;have:=ad (w-c) e ⟨k c,aA c d,az c d,J⟩;omega}
simp only[aS,show e≠0 by omega,↓reduceIte] at V;obtain⟨D,L,Q⟩:=V;exact⟨D,L,Q,λ_ hne'=>(hne' i).elim⟩}
{
have a3:1<=c:=by by_contra E;simp[show c=0 by omega] at i
refine⟨(c:g p)⁻¹•B (c-1),?_,?_,λ_ _=>by rw[bu,es i,bI]⟩
{have:=ay _ (c:g p)⁻¹ (ah (c-1) (by omega));rwa[show w-(c-1)-1=w-c by omega] at this}
{rw[bU,<-am (c-1) (by omega),show c-1+1=c by omega];rw[show ((c-1:ℕ):g p)+1=(c:g p) by rw[<-kQ,show c-1+1=c by omega],bu,b4 i,bI]}}}
choose D L Q hPB using aE
have aW:∀c ≤ w,∃z∈Y (F (p-2) h) (w-c-1) (e-2),(w<c+1->z=0)/\(e<=1->z=0)/\M z=((c+1:g p)•(if x:c+1<=w then D (c+1) x else 0))-B c:=by{
intro c d
by_cases aV:w<c+1
{
have a2:c=w:=by omega
refine⟨0,ap _,λ_=>rfl,λ_=>rfl,?_⟩;rw[jz (by omega),cb,dQ,show B c=0 from aL c d aV,bA,a7]}
{
have y:c+1<=w:=by omega
by_cases i:((c+1:ℕ):g p)=0
{
have a1:p<=c+1:=by{have aZ:p ∣ c+1:=(gs (c+1) p).mp i;exact nP (by omega) aZ}
have aU:M (-B c)=0:=by{
rw[cc,<-am c d];have:((c+1:ℕ):g p)=(c:g p)+1:=by push_cast;rfl
rw[<-this,i,dd,bA]}
by_cases aN:e<=1
{
have aK:e=1:=by omega
exfalso;subst aK;omega}
{
have al:aS (F (p-2) h) (w-c-1) (e-1) (-B c):=by{
by_contra J;have a5:=ad (w-c-1) (e-1) ⟨-B c,bP _ (ah c d),aU,J⟩;have ao:2*p*(e-1)+2*p=2*p*e:=by have:=mw (2*p) e 1;omega
omega}
simp only[aS,show e-1≠0 by omega,↓reduceIte] at al;obtain⟨z,P,N⟩:=al;refine⟨z,P,λx=>by omega,λx=>by omega,?_⟩;simp[y,show (c+1:g p)=0 by rw[<-kQ];exact i,N]}}
{refine⟨0,ap _,λx=>by omega,λ_=>rfl,?_⟩;simp only[hu y,a7];have ab:=hPB (c+1) y (by omega) i;simp only[i0] at ab;rw[show (c+1:g p)=((c+1:ℕ):g p) by push_cast;rfl,ab,bJ]}}}
choose z P hQw hQ1 N using aW
let j:ℕ->W (g p) r:=λc=>if x:c<=w then D c x else 0
let n:ℕ->W (g p) r:=λc=>if x:c<=w then z c x else 0
let H:W (g p) (r+1):=bE w j n;have aJ:H∈Y (aD O (Z (o r) 1)++(F (p-2) h).map (A r)) w (e-1):=hW _ ak aq j n (λc d=>by simp[j,d,L c d]) (λc d=>by simp[n,d,show e-1-1=e-2 by omega,P c d]) (λc d aG=>by simp[n,d,hQw c d aG]) (λaN c d=>by simp[n,d,hQ1 c d (by omega)]);have aT:M H=G:=by{
rw[gx w j n (by simp[j]),ag];refine aH rfl λc d=>?_;have y:c<=w:=by have:=ea.mp d;omega
have ao:M (j c)=k c:=by simp[j,y,Q c y]
have aP:(c+1:g p)•j (c+1)-M (n c)=B c:=by simp only[j,n,hu y,N c y];abel
dsimp only;rw[ao,aP]}
exact aF (by simp[aS,show e≠0 by omega];exact⟨H,aJ,aT⟩)}
lemma lT {r w e h:ℕ} (y:ae (u K r)) (aS:∀c∈y,c≠0) (bz:1<=h) (L B:ℕ->W K r) (am:∀c < h,L c∈Y y (w-c) e) (aO:∀c,h<=c->L c=0) (Q:∀c < h,B c∈Y y (w-c-1) (e-1)) (ay:∀c,h<=c->B c=0) (ax:∀c < h,w<c+1->B c=0) (aA:e=0->∀c < h,B c=0):bE w L B∈Y (aD h (Z (o r) 1)++y.map (A r)) w e:=by{
let G:=aD h (Z (o r) 1)++y.map (A r);have bk:∀c∈G,c≠0:=by{
intro c aL;rcases di.mp aL with aC | i
{rw[dg aC];intro V;have:=ao V (o r);simp at this}
{obtain⟨v,bc,rfl⟩:=ba.mp i;intro V;exact aS v bc (by ext n;simpa[A] using ao V n.castSucc)}}
have ai:=hW y aS (dR (w+1)) L B (λc _=>by by_cases E:c<h;exact am c E;rw[aO c (by omega)];exact ap _) (λc _=>by by_cases E:c<h;exact Q c E;rw[ay c (by omega)];exact ap _) (λc _ ah=>by by_cases E:c<h;exact ax c E ah;exact ay c (by omega)) (λJ c _=>by by_cases E:c<h;exact aA J c E;exact ay c (by omega));rw[bL G bk];refine⟨ai.1,ai.2.2,λx bD=>⟨aR _ _ (ai.2.1 x),λd bC=>?_⟩⟩
by_cases aU:Z (o r) (1:K)∈d
{
have M:z G d=z (aD (w+1) (Z (o r) 1)++y.map (A r)) d:=by{simp[G,bB,cN,aU]}
have:=bx _ (w-e) d (ai.2.1 x);rwa[show r+1-U K d=1 by omega,<-M] at this}
{
simp only[bE,aJ];refine bq _ λc aL=>?_
by_cases j:c<h
{
by_cases aP:d=D K r
{
rw[aP,cy];apply (cn _ _ _).mpr;intro bA aG;simp only[O,bj] at aG;obtain⟨aF,a6,T,aY,rfl⟩:=c9.mp (db _ _ aG);have bl:aF (o r)=c:=by simp[ks _ _ a6]
have aX:T (o r)=0:=by{
rcases dD.mp (eB aY) with i | i
{simp only[P] at i;split_ifs at i;simp at i;exact cC _ T i}
{
simp only[N] at i;split_ifs at i
{rw[ar,c7] at i;have ak:=ar.mpr λV=>i (by rw[V,ag]);simp only[P] at ak;split_ifs at ak;simp at ak;exact cC _ T ak}
{simp at i}}}
have a7:(X (o r)^c*(P (L c) x+N (o r) (P (B c)) x)).IsHomogeneous (w-e):=by{
by_cases aV:e<=w-c
{
have bn:(P (L c) x).IsHomogeneous (w-e-c):=by{simp only[P];split_ifs;exact a1 _ _ _;exact(show w-c-e=w-e-c by omega) ▸ dn (aR _ _ ((am c j).2.1 _))}
have bi:(N (o r) (P (B c)) x).IsHomogeneous (w-e-c):=by{
by_cases ah:w<c+1;simp[ax c j ah,N,P,a1]
by_cases J:e=0;simp[aA J c j,N,P,a1]
by_cases aM:w-c-1<e-1;simp[(Q c j).2.2 aM,N,P,a1]
simp only[N];split_ifs;simp only[P];split_ifs;simp[a1];convert (b5 _ _).mul (dn (aR _ _ ((Q c j).2.1 _))) using 2;omega;exact a1 _ _ _}
have bv:c<=w:=by have:=ea.mp aL;omega
exact(show 1*c+(w-e-c)=w-e by omega) ▸ ((ji K (o r)).pow c).mul (bn.add bi)}
{
rw[(am c j).2.2 (by omega),show N (o r) (P (B c)) x=0 by{
by_cases bm:w<c+1;. simp[ax c j bm,N,P]
by_cases J:e=0;. simp[aA J c j,N,P]
simp[(Q c j).2.2 (by omega),N,P]},
show P (0:W K r) x=0 by simp[P],aW,ag]
exact a1 _ _ _}}
have aK:=a7 (ar.mp aG);rw[bf,bp _ _ (λ_=>by simp),bO] at aK;have be:∑n∈af.filter (λn:Fin (r+1)=>n.val<r),(aF+T) n=∑n:Fin r,(aF+T) n.castSucc:=cE (λn a2=>⟨n.val,(ad.mp a2).2⟩) (λ_ _=>aB _) (λ_ _ _ _ ab=>Fin.ext (by simpa using au Fin.val ab)) (λe _=>⟨e.castSucc,by simp[e.2],by ext;rfl⟩) (λ_ _=>rfl);have M:z G (D K r)=h:=by{
rw[bB,cN,al (by simp[az])];have:∀F:ae (u K r),z (F.map (A r)) (D K r)=0:=λF=>by{
induction F with
| nil=>simp[bS]
| cons a F aE=>rw[a9,aI,aw (by simp[az,A]),aQ,aE]}
rw[this,aW]}
rw[be,<-cy,M];simp only[dq,bl,aX,aW] at aK ⊢;simp at aK;omega}
{
let k:aj K (u K r):=(d ⊓ D K r).comap (A r);have aH:k.map (A r)=d ⊓ D K r:=by{
ext H;simp only[b0,e4,k];exact⟨λ⟨bw,a3,ab⟩=>ab ▸ a3,λ⟨aC,i⟩=>by{
have aN:A r (S r H)=H:=by ext m;refine av (by simpa[A] using i.symm) (λn=>by simp[A,S]) m
exact⟨S r H,by rwa[aN],aN⟩}⟩}
have bu:U K k+1=r:=by{
have a4:d ⊔ D K r=⊤:=by by_contra a0;have aV:=fT (hg.mpr a0);rw[bF,a5] at aV;have aC:=dy (eg:d<=d ⊔ D K r) (by have aT:=d6 (eg (a:=d) (b:=D K r));omega);have i:=dy (dG:D K r<=d ⊔ D K r) (by have aT:U K ↥(D K r)<=U K ↥(d ⊔ D K r):=d6 dG;rw[bR] at aT ⊢;omega);exact aP (aC.trans i.symm)
have a8:=df d (D K r);rw[a4,bF,a5,bR] at a8;have bo:dp (A (K:=K) r):=λH bs ab=>by ext n;simpa[A] using ao ab n.castSucc
have bt:U K k=U K ↥(d ⊓ D K r):=by rw[<-aH];exact(cu bo k).symm
omega}
have M:z G d=h+z y k:=by{
rw[bB,cN,al aU];congr 1;have bg:∀F:ae (u K r),z (F.map (A r)) d=z F k:=λF=>by{
induction F with
| nil=>simp[bS]
| cons a F aE=>{
rw[a9,aI,aI,aE];have:A r a∈d ↔ a∈k:=by change A r a∈d ↔ A r a∈d ⊓ D K r;exact⟨λE=>⟨E,by simp[az,A]⟩,λE=>E.1⟩
simp[this]}}
exact bg y}
have aZ:aq d (w-e+1-z G d) (P (L c) x):=by simp only[P];split_ifs;exact ap _;have:=bx y (w-c-e) k ((am c j).2.1 (af.filter λH:Fin r=>H.castSucc∈x));rw[show r-U K k=1 by omega] at this;exact bd d (by rw[M];omega) (fj d k (aH.symm ▸ fc) this)
have br:aq d (w-e+1-z G d) (N (o r) (P (B c)) x):=by{
by_cases ah:w<c+1;. simp[ax c j ah,N,P];exact ap _
by_cases J:e=0;. simp[aA J c j,N,P];exact ap _
by_cases aM:w-c-1<e-1;. simp[(Q c j).2.2 aM,N,P];exact ap _
simp only[N];split_ifs
{
simp only[P];split_ifs
{rw[ag];exact ap _}
{
have:=bx y (w-c-1-(e-1)) k ((Q c j).2.1 (af.filter λH:Fin r=>H.castSucc∈x.erase (o r)));rw[show r-U K k=1 by omega] at this;exact bh d _ (bd d (by rw[M];omega)
 (fj d k (aH.symm ▸ fc) this))}}
{exact ap _}}
exact bh d _ (gd d aZ br)}}
{simp[aO c (by omega),ay c (by omega),O,P,N]}}}
end
lemma mh {p r w e:ℕ} [cV (cH p)] (bQ:5<=p) (i:ae (u (g p) r)) (bv:∀c∈i,c≠0) (aA:ℕ) (am:∀aL aZ,HasCohom (F (p-2) i) aL aZ->2*p*aZ<=2*aL+p*aA) (a5:2*w+p*aA+4<2*p*e):¬HasCohom (F (p-2) (Z (o r) 1::i.map (A r))) w e:=by{
have bl:F (p-2) (Z (o r) (1:g p)::i.map (A r))=aD (p-2) (Z (o r) 1)++(F (p-2) i).map (A r):=by rw[ef,bT]
rw[bl];have ab:=aX (p-2) bv;rintro⟨L,O,bc,bk⟩;have bK:∀c∈aD (p-2) (Z (o r) (1:g p))++(F (p-2) i).map (A r),c≠0:=by{
intro c h;rcases di.mp h with H | Q
{rw[dg H];intro G;have:=ao G (o r);simp at this}
{obtain⟨v,aE,rfl⟩:=ba.mp Q;intro G;exact ab v aE (by ext S;simpa[A] using ao G S.castSucc)}}
have be:z (aD (p-2) (Z (o r) (1:g p))++(F (p-2) i).map (A r)) (D (g p) r)=(p-3)+1:=by{
rw[bB,cN,al (by simp[az])];have:∀ad:ae (u (g p) r),z (ad.map (A r)) (D (g p) r)=0:=λad=>by{
induction ad with
| nil=>simp[bS]
| cons a ad bF=>rw[a9,aI,aw (by simp[az,A]),aQ,bF]}
rw[this,aW];omega}
have aN:=ex be O;have a3:∀P y,y∈(L P).support->y (o r)<=w:=λP y a8=>by have H:=aR _ (w-e) (O.2.1 P) (ar.mp a8);rw[bf,bp _ _ (λ_=>by simp)] at H;have:=dA (f:=λS=>y S) (λ_ _=>ch _) (aB (o r));simp at H;omega
have bG:L∈Y (aD (w+1) (Z (o r) 1)++(F (p-2) i).map (A r)) w e:=by{
rw[bL _ (by{
intro c h;rcases di.mp h with H | Q
{rw[dg H];intro G;have:=ao G (o r);simp at this}
{obtain⟨v,aE,rfl⟩:=ba.mp Q;intro G;exact ab v aE (by ext S;simpa[A] using ao G S.castSucc)}})]
refine⟨O.1,O.2.2,λP bV=>⟨aR _ _ (O.2.1 P),λV bR=>?_⟩⟩
by_cases aK:Z (o r) (1:g p)∈V
{have:=bx _ (w-e) V (O.2.1 P);rw[show r+1-U (g p) V=1 by omega] at this;simpa[bB,cN,aK] using this}
{
have:w+1<=z (aD (w+1) (Z (o r) (1:g p))++(F (p-2) i).map (A r)) V:=by{rw[bB,cN,al aK];omega}
rw[show w-e+1-_=0 by omega];exact dv V _}}
obtain⟨_,bh,ax,bs,bO⟩:=iV (F (p-2) i) ab el bG;let E:=λc=>aC c L;let B:=λc=>ai c L;have aO:∀c,p-2<=c->E c=0:=λc h=>by funext I;exact dx λy T=>by have:=aN _ y T;omega
have bz:∀c,p-2<=c->B c=0:=λc h=>by funext I;simp only[ai,B,aM];rw[dx λy T=>by have:=aN _ y T;omega,ag]
have aJ:L=bE w E B:=hK w L a3;have bC:E (w+1)=0:=by funext I;exact dx λy T=>by have:=a3 _ y T;omega
have aq:=gx w E B bC;rw[<-aJ,bc] at aq;have bm:∀c ≤ w,M (E c)=0:=λc h=>by have:=au (aC c) aq.symm;simp only[f0,aw h] at this;rw[this];funext I;simp[aC,aY]
have aU:∀c ≤ w,(c+1:g p)•E (c+1)=M (B c):=λc h=>by{
have:=au (ai c) aq.symm;simp only[fC,aw h] at this;have N:ai c (0:W (g p) (r+1))=0:=by funext I;simp[ai,aY]
rw[N] at this;exact jt.mp this}
have bi:1<=e:=by by_contra N;push Not at N;have bd:e=0:=nN.mp N;subst bd;simp at a5
have bD:∀c ≤ w,∃x∈Y (F (p-2) i) (w-c) (e-1),(p-2<=c->x=0)/\M x=E c/\(1<=c->c<p-2->(c:g p)•x=B (c-1)):=by{
intro c h
by_cases br:c=0
{
subst br;have a2:aS (F (p-2) i) w e (E 0):=by by_contra af;have:=am w e ⟨E 0,by simpa using bh 0 (ch _),bm 0 (ch _),af⟩;omega
simp only[aS,show e≠0 by omega,↓reduceIte] at a2;obtain⟨x,aF,aG⟩:=a2;exact⟨x,by simpa using aF,λd=>by omega,aG,λd=>by omega⟩}
{
by_cases a1:c<p-2
{
have aP:(c:g p)≠0:=by{intro G;have bw:=(gs c p).mp G;have:=nP (by omega) bw;omega}
refine⟨(c:g p)⁻¹•B (c-1),by{have:=ay _ (c:g p)⁻¹ (ax (c-1) (by omega));rwa[show w-(c-1)-1=w-c by omega] at this},
 λd=>by omega,
 by{rw[bU,<-aU (c-1) (by omega),show c-1+1=c by omega];rw[show ((c-1:ℕ):g p)+1=(c:g p) by rw[<-kQ,show c-1+1=c by omega],bu,b4 aP,bI]},
 λ_ _=>by rw[bu,es aP,bI]⟩}
{exact⟨0,ap _,λ_=>rfl,by rw[a7,aO c (by omega)],λ_ d=>by omega⟩}}}
choose x aF hPhi aG hPB using bD
have bn:∀c ≤ w,∃J∈Y (F (p-2) i) (w-c-1) (e-2),(p-2<=c->J=0)/\(w<c+1->J=0)/\(e<=1->J=0)/\M J=((c+1:g p)•(if d:c+1<=w then x (c+1) d else 0))-B c:=by{
intro c h
by_cases a1:p-2<=c
{exact⟨0,ap _,λ_=>rfl,λ_=>rfl,λ_=>rfl,by simp[bz c a1,a7,show∀d,x (c+1) d=0 from λd=>hPhi (c+1) d (by omega)]⟩}
{
by_cases bg:w<c+1
{
exact⟨0,ap _,λd=>by omega,λ_=>rfl,λ_=>rfl,
by rw[jz (by omega),cb,dQ,show B c=0 from bs c h bg,bA,a7]⟩}
{
have n:c+1<=w:=by omega
by_cases bN:c=p-3
{
have aT:M (-B c)=0:=by{rw[cc,<-aU c h,aO (c+1) (by omega),cb,bA]}
have a0:x (c+1) n=0:=hPhi (c+1) n (by omega);have bH:2*(w-c-1)+p*aA<2*p*(e-1):=by{
have bW:2*p*(e-1)+2*p=2*p*e:=by rw[<-mul_add_one,Nat.sub_add_cancel bi]
have bM:3<=p:=by have:=Fact.out (p:=cH p);omega
omega}
by_cases a6:e<=1
{
have N:B c=0:=by{
by_contra bt;have:=am (w-c-1) (e-1) ⟨-B c,bP _ (ax c h),aT,by{simp[aS,show e-1=0 by omega];exact bt}⟩
omega}
exact⟨0,ap _,λd=>by omega,λd=>by omega,λ_=>rfl,
 by simp[n,a0,N,a7]⟩}
{
have a4:aS (F (p-2) i) (w-c-1) (e-1) (-B c):=by{by_contra af;have:=am (w-c-1) (e-1) ⟨-B c,bP _ (ax c h),aT,af⟩;omega}
simp only[aS,show e-1≠0 by omega,↓reduceIte] at a4;obtain⟨J,ak,ah⟩:=a4;exact⟨J,ak,λd=>by omega,λd=>by omega,λd=>by omega,
 by simp[n,a0,ah]⟩}}
{
have bj:c+1<p-2:=by omega
refine⟨0,ap _,λd=>by omega,λd=>by omega,λ_=>rfl,?_⟩;simp only[hu n,a7];have aV:=hPB (c+1) n (by omega) bj;simp only[i0] at aV;rw[show (c+1:g p)=((c+1:ℕ):g p) by push_cast;rfl,aV,bJ]}}}}
choose J ak hQhi hQw hQ1 ah using bn
let k:ℕ->W (g p) r:=λc=>if d:c<=w then x c d else 0
let j:ℕ->W (g p) r:=λc=>if d:c<=w then J c d else 0
let av:W (g p) (r+1):=bE w k j;have bq:av∈Y (aD (p-2) (Z (o r) 1)++(F (p-2) i).map (A r)) w (e-1):=lT _ ab (by omega) k j (λc _=>by by_cases d:c<=w;simp[k,d,aF c d];simp[k,d]) (λc h=>by by_cases d:c<=w;simp[k,d,hPhi c d h];simp[k,d]) (λc _=>by by_cases d:c<=w;simp[j,d,show e-1-1=e-2 by omega,ak c d];simp[j,d]) (λc h=>by by_cases d:c<=w;simp[j,d,hQhi c d h];simp[j,d]) (λc _ hwu=>by by_cases d:c<=w;simp[j,d,hQw c d hwu];simp[j,d]) (λa6 c _=>by by_cases d:c<=w;simp[j,d,hQ1 c d (by omega)];simp[j,d]);have bo:M av=L:=by{
rw[gx w k j (by simp[k]),aJ];refine aH rfl λc h=>?_;have n:c<=w:=by have:=ea.mp h;omega
have H:M (k c)=E c:=by simp[k,n,aG c n]
have Q:(c+1:g p)•k (c+1)-M (j c)=B c:=by simp only[k,j,hu n,ah c n];abel
dsimp only;rw[H,Q]}
exact bk (by simp[aS,show e≠0 by omega];exact⟨av,bq,bo⟩)}
section
variable {K:Type*} [aa K]
lemma kt {r:ℕ} (d c:W K r):bG (d+c)=bG d+bG c:=by{funext I;simp only[bG,O,bj,aJ,bg];rw[<-c6];refine aH rfl λx _=>by split_ifs<;>ring}
lemma h3 {r:ℕ}:bG (0:W K r)=0:=by{funext I;simp[bG,bg]}
lemma jV {r:ℕ} (f:ac (Fin r) K) (c:W K r):bG (O f c)=O f (bG c):=by{funext I;simp only[bG,bg,O,bt];refine aH rfl λi _=>by split_ifs<;>ring}
lemma jW {r:ℕ} (a:Fin r) (d:W K r):bG (N a d)=O (X a) d-N a (bG d):=by{
funext I;simp only[bG,O,cM]
by_cases e:a∈I
{
simp only[N,e,↓reduceIte,bt];have z:∑c:Fin r,X c*bg c (N a d) I=∑c∈af.erase a,X c*bg c (N a d) I:=by rw[<-g4 af _ (aB a)];simp[bg,e]
rw[z];have y:C (ah K a (I.erase a))*∑c:Fin r,X c*bg c d (I.erase a)=X a*d I+∑c∈af.erase a,C (ah K a (I.erase a))*(X c*bg c d (I.erase a)):=by{
rw[bt,<-g4 af _ (aB a)];congr 1;simp only[bg,ey a I,↓reduceIte,eQ e];have k:ah K a (I.erase a)*ah K a (I.erase a)=1:=by simp[ah,<-cr,<-cJ,cI]
calc C (ah K a (I.erase a))*(X a*(C (ah K a (I.erase a))*d I))
_=C (ah K a (I.erase a)*ah K a (I.erase a))*(X a*d I):=by rw[aL];ring
_=X a*d I:=by rw[k,bV,bK]}
rw[show C (ah K a (I.erase a))*∑c,X c*bg c d (I.erase a)=C (ah K a (I.erase a))*bG d (I.erase a) from rfl] at y;rw[y,sub_add_eq_sub_sub,bJ,dQ,<-eE];refine aH rfl λc E=>?_;have i:c≠a:=(a2.mp E).1
by_cases h:c∈I
{simp[bg,h,a2.mpr ⟨i,h⟩]}
{
have x:c ∉ I.erase a:=λA=>h (dV A);have D:a∈insert c I:=ew e;simp only[bg,N,h,x,D,↓reduceIte];rw[show (insert c I).erase a=insert c (I.erase a) from hJ i];rcases lt_or_gt_of_ne i with o | u
{have j:=g3 (K:=K) o x;have n:=eF (K:=K) (gT o) (I:=I);rw[j,n,dS];ring}
{have j:=hQ (K:=K) (gT u) (I:=I.erase a);have n:=hR (K:=K) u e;rw[j,n,dS];ring}}}
{
simp only[N,e,↓reduceIte,cB];rw[cw a]
{
simp only[bg,e,↓reduceIte,N,cD,dX e];have k:ah K a I*ah K a I=1:=by simp[ah,<-cr,<-cJ,cI]
calc X a*(C (ah K a I)*(C (ah K a I)*d I))
_=C (ah K a I*ah K a I)*(X a*d I):=by rw[aL];ring
_=X a*d I:=by rw[k,bV,bK]}
{
intro c _ i;by_cases h:c∈I
{simp[bg,h]}
{simp[bg,h,N,e,dC,Ne.symm i]}}
{intro F;exact(F (aB a)).elim}}}
lemma lF {r:ℕ} (v:u K r) (c:W K r):bG (G v c)=O (V v) c-G v (bG c):=by{
funext I;have e:bG (G v c) I=∑a:Fin r,C (v a)*bG (N a c) I:=by{
simp only[bG,O,aJ,bg,G,bt]
conv_rhs=>rw[dM]
refine aH rfl λk _=>?_
by_cases d:k∈I
{simp[d]}
{simp only[d,↓reduceIte,bt];refine aH rfl λa _=>by ring}}
rw[e];simp_rw [jW,cM,mul_sub,hP];simp[O,V,fK,G,bt,bz,jn,bk]}
lemma lK {r s:ℕ} (h:u K r→ₗ[K] u K s) (y:W K r):Q h (bG y)=bG (Q h y):=by{
let c:∀{m:ℕ},an (Fin m)->W K m:=λ{m} I J=>if J=I then 1 else 0
have ab:∀(x:ℕ) (I:an (Fin r)),I.card=x->Q h (bG (c I))=bG (Q h (c I)):=by{
intro x;induction x with
| zero=>{
intro I z;have j:I=∅:=mK.mp z;subst j;have S:bG (c (∅:an (Fin r)))=0:=by funext J;simp[bG,O,bg,c]
rw[S,cL];have P:Q h (c (∅:an (Fin r)))=c (∅:an (Fin s)):=by funext J;simp[Q,c,aV,bm,b7,O]
rw[P];funext J;simp[bG,O,bg,c]}
| succ x n=>{
intro I z;have L:I.Nonempty:=eb.mp (by omega);let a:=I.min' L;let e:=I.erase a;have F:a∈I:=Finset.min'_mem I L;have af:a ∉ e:=ey a I;have U:ah K a e=1:=by{
have ad:(e.filter (λD=>D<a)).card=0:=mK.mpr (Finset.filter_eq_empty_iff.mpr λD T=>
 eY.mpr (Finset.min'_le I D (dV T)))
simp[ah,ad]}
have V:c I=N a (c e):=by{
funext J;simp only[N,c]
by_cases o:a∈J
{
rw[aw o]
by_cases k:J.erase a=e
{
have A:J=I:=by rw[<-eQ o,k,eQ F]
rw[aw A,aw k,k,U,bV,bK]}
{have A:J≠I:=λj=>k (j ▸ rfl);rw[al A,al k,ag]}}
{rw[al o,al (λj:J=I=>o (j ▸ F))]}}
rw[V,jW,cT,e6,linSubst_X,show N a (c e)=G (Z a 1) (c e) from ev a _,show N a (bG (c e))=G (Z a 1) (bG (c e)) from ev a _];rw[gF,gF,n e (by rw[cS F,z];omega),lF]}}
have H:y=∑I:an (Fin r),O (y I) (c I):=by funext J;simp[O,c]
have M:∀(d:an (an (Fin r))) (i:an (Fin r)->W K r),Q h (bG (∑I∈d,i I))=∑I∈d,Q h (bG (i I)):=by{
intro d i;induction d using b3 with
| empty=>simp[h3,cL]
| insert a d E n=>simp[ce E,kt,fM,n]}
have Y:∀(d:an (an (Fin r))) (i:an (Fin r)->W K r),bG (Q h (∑I∈d,i I))=∑I∈d,bG (Q h (i I)):=by{
intro d i;induction d using b3 with
| empty=>simp[h3,cL]
| insert a d E n=>simp[ce E,kt,fM,n]}
conv_lhs=>rw[H]
conv_rhs=>rw[H]
rw[M,Y];refine aH rfl λI _=>?_;rw[jV,e6,e6,jV,ab I.card I rfl]}
end
section
variable {K:Type*} [bb K]
lemma jJ {r:ℕ} (k:ae (u K (r+1))) (c:aj K (u K (r+1))):let m:=z k (D K r)
 aq c (m+z (ab k) ((c ⊓ D K r).comap (A r))-z k c) (aK k (D K r)):=by{
classical
intro m;let x:aj K (u K r):=(c ⊓ D K r).comap (A r);have G:∀(e:ae (u K (r+1))),((e.filter (λn=>decide (n ∉ D K r))).filter (λn=>decide (n∈c))).length+z e c=z e (D K r)+z (ab e) x:=by{
intro e;induction e with
| nil=>simp[bS,ab]
| cons a e o=>{
by_cases h:a∈D K r
{
have E:S r a∈x ↔ a∈c:=by{
have J:A r (S r a)=a:=by ext H;refine av (by simpa[A] using h.symm) (λM=>by simp[A,S]) H
change A r (S r a)∈c ⊓ D K r ↔ a∈c;rw[J];exact⟨λj=>j.1,λj=>⟨j,h⟩⟩}
have y:ab (a::e)=S r a::ab e:=by simp[ab,h]
rw[y,aI,aI,aI,aw h,aQ];simp only[br,h,f4,c3,cx,↓reduceIte]
by_cases d:a∈c
{simp only[d,E.mpr d,↓reduceIte,aQ];exact o}
{have:S r a ∉ x:=λL=>d (E.mp L);simp only[d,this,↓reduceIte];omega}}
{
have y:ab (a::e)=ab e:=by simp[ab,h]
rw[y,aI,aI,al h];simp only[br,h,h4,dO,↓reduceIte]
by_cases d:a∈c
{simp only[d,dO,↓reduceIte,ct,aQ];omega}
{simp only[d,c3,cx,↓reduceIte];omega}}}}
have F:∀(i:ae (u K (r+1))),aq c (i.filter (λn=>decide (n∈c))).length (i.map V).prod:=by{
intro i;induction i with
| nil=>simp[dv]
| cons a i o=>{
simp only[a9,ho,br]
by_cases d:a∈c
{simp only[d,dO,↓reduceIte,ct];have:=eh c (gD d) o;exact bd c (by omega) this}
{simp only[d,c3,cx,↓reduceIte];exact bh c _ o}}}
exact bd c (by have j:=G k;dsimp[m,x] at j ⊢;omega) (F _)}
lemma jK {r:ℕ} (d:ae (u K (r+1))) (E i:ℕ) (α:W K r) (Q:α∈Y (ab d) E i) (c:aj K (u K (r+1))) (I:an (Fin (r+1))):let m:=z d (D K r)
 aq c (E+m-i+(r+1-U K c)-(if c<=D K r then 1 else 0)-z d c) (O (aK d (D K r)) (P α) I):=by{
intro m
by_cases ax:I.card=i
{
by_cases ar:i<=E
{
simp only[O,P];by_cases V:o r∈I
{simp only[V,↓reduceIte,ag];exact ap _}
{
simp only[V,↓reduceIte];let e:aj K (u K r):=(c ⊓ D K r).comap (A r);have Z:e.map (A r)=c ⊓ D K r:=by{
ext y;simp only[b0,e4,e];exact⟨λ⟨aB,N,L⟩=>L ▸ N,λ⟨H,F⟩=>by{
have n:A r (S r y)=y:=by ext J;refine av (by simpa[A] using F.symm) (λT=>by simp[A,S]) J
exact⟨S r y,by rwa[n],n⟩}⟩}
have ay:dp (A (K:=K) r):=λy aG L=>by ext T;simpa[A] using ao L T.castSucc
have am:U K e=U K ↥(c ⊓ D K r):=by rw[<-Z];exact(cu ay e).symm
have ai:=df c (D K r);rw[bR] at ai;have aF:U K ↥(c ⊔ D K r)<=r+1:=by have:=dz (c ⊔ D K r);rwa[a5] at this
have ak:r-U K e=(r+1-U K c)-(if c<=D K r then 1 else 0):=by{
by_cases k:c<=D K r
{rw[aw k,am,inf_of_le_left k];omega}
{
rw[al k];have aC:r<U K ↥(c ⊔ D K r):=by by_contra aE;have n:=dy dG (by show U K ↥(D K r)=U K ↥(c ⊔ D K r);have au:U K ↥(D K r)<=U K ↥(c ⊔ D K r):=d6 dG;rw[bR] at au ⊢;omega);exact k (n ▸ eg)
omega}}
have H:=jJ d c;have F:=fj c e (Z.symm ▸ fc) (bx (ab d) (E-i) e (Q.2.1 (af.filter λy:Fin r=>y.castSucc∈I)));have aH:i<=E:=ar;have aA:z d c<=z d (D K r)+z (ab d) e:=by{
have ah:∀(x:ae (u K (r+1))),z x c<=z x (D K r)+z (ab x) e:=by{
intro x;induction x with
| nil=>simp[bS,ab]
| cons a x G=>{
by_cases j:a∈D K r
{
have ad:S r a∈e ↔ a∈c:=by{
have n:A r (S r a)=a:=by ext J;refine av (by simpa[A] using j.symm) (λaD=>by simp[A,S]) J
change A r (S r a)∈c ⊓ D K r ↔ a∈c;rw[n];exact⟨λM=>M.1,λM=>⟨M,j⟩⟩}
simp only[ab,br,j,dO,↓reduceIte,a9,aI,aw j,aQ]
by_cases h:a∈c
{rw[aw h,aw (ad.mpr h),aQ,aQ];exact G}
{rw[al h,al (λN=>h (ad.mp N))];unfold ab at G;omega}}
{
simp only[ab,br,j,c3,cx,↓reduceIte,aI,al j]
by_cases h:a∈c
{rw[aw h,aQ];unfold ab at G;omega}
{rw[al h];unfold ab at G;omega}}}}
exact ah d}
have az:z (ab d) (m1 (A r) (c ⊓ D K r))=z (ab d) e:=rfl;rw[az] at H;rw[ak] at F;dsimp[m] at H ⊢;exact bd c (by by_cases k:c<=D K r<;>simp only[k,↓reduceIte] at F ⊢<;>omega) (eh c H F)}}
{simp only[O];rw[Q.2.2 (by omega),show P (0:W K r) I=0 by simp[P],ag];exact ap _}}
{simp only[O];rw[d7 Q.1 I ax,ag];exact ap _}}
lemma ix {r:ℕ} (d:ae (u K (r+1))) (T H:ℕ) (α:W K r) (Z:α∈Y (ab d) T H) (c:aj K (u K (r+1))) (I:an (Fin (r+1))):let m:=z d (D K r)
 aq c (T+m-H+(r+1-U K c)-1-z d c) ((∑k:Fin (r+1),N k (O (aA k (aK d (D K r))) (P α))) I):=by{
intro m;simp only[aJ];refine bq _ λk _=>?_;simp only[N];by_cases ah:k∈I
{
simp only[ah,↓reduceIte];refine bh c _ ?_;simp only[O]
by_cases au:(I.erase k).card=H
{
by_cases aH:H<=T
{
simp only[P];by_cases ai:o r∈I.erase k
{simp only[ai,↓reduceIte,ag];exact ap _}
{
simp only[ai,↓reduceIte];let i:aj K (u K r):=(c ⊓ D K r).comap (A r);have ak:i.map (A r)=c ⊓ D K r:=by{
ext G;simp only[b0,e4,i];exact⟨λ⟨aL,J,ad⟩=>ad ▸ J,λ⟨Q,F⟩=>by{
have y:A r (S r G)=G:=by ext M;refine av (by simpa[A] using F.symm) (λV=>by simp[A,S]) M
exact⟨S r G,by rwa[y],y⟩}⟩}
have aC:dp (A (K:=K) r):=λG aF ad=>by ext V;simpa[A] using ao ad V.castSucc
have az:U K i=U K ↥(c ⊓ D K r):=by rw[<-ak];exact(cu aC i).symm
have ar:=df c (D K r);rw[bR] at ar;have aO:U K ↥(c ⊔ D K r)<=r+1:=by have:=dz (c ⊔ D K r);rwa[a5] at this
have ax:r-U K i=(r+1-U K c)-(if c<=D K r then 1 else 0):=by{
by_cases x:c<=D K r
{rw[aw x,az,inf_of_le_left x];omega}
{
rw[al x];have aM:r<U K ↥(c ⊔ D K r):=by by_contra aG;have y:=dy dG (by show U K ↥(D K r)=U K ↥(c ⊔ D K r);have aE:U K ↥(D K r)<=U K ↥(c ⊔ D K r):=d6 dG;rw[bR] at aE ⊢;omega);exact x (y ▸ eg)
omega}}
have Q:=i7 c k (jJ d c);have F:=fj c i (ak.symm ▸ fc) (bx (ab d) (T-H) i (Z.2.1 (af.filter λG:Fin r=>G.castSucc∈I.erase k)));have aP:z d c<=m+z (ab d) i:=by{
have am:∀(j:ae (u K (r+1))),z j c<=z j (D K r)+z (ab j) i:=by{
intro j;induction j with
| nil=>simp[bS,ab]
| cons a j n=>{
by_cases h:a∈D K r
{
have L:S r a∈i ↔ a∈c:=by{
have y:A r (S r a)=a:=by ext M;refine av (by simpa[A] using h.symm) (λV=>by simp[A,S]) M
change A r (S r a)∈c ⊓ D K r ↔ a∈c;rw[y];exact⟨λE=>E.1,λE=>⟨E,h⟩⟩}
simp only[ab,br,h,dO,↓reduceIte,a9,aI,aw h,aQ]
by_cases e:a∈c
{rw[aw e,aw (L.mpr e),aQ,aQ];exact n}
{rw[al e,al (λJ=>e (L.mp J))];unfold ab at n;omega}}
{
simp only[ab,br,h,c3,cx,↓reduceIte,aI,al h]
by_cases e:a∈c
{rw[aw e,aQ];unfold ab at n;omega}
{rw[al e];unfold ab at n;omega}}}}
exact am d}
have aB:z (ab d) (m1 (A r) (c ⊓ D K r))=z (ab d) i:=rfl;rw[aB] at Q;rw[ax] at F;dsimp[m] at Q ⊢
by_cases x:c<=D K r
{
simp only[x,↓reduceIte] at F;have aN:z d c=z d (D K r)+z (ab d) i:=by{
have ay:∀(j:ae (u K (r+1))),z j c=z j (D K r)+z (ab j) i:=by{
intro j;induction j with
| nil=>simp[bS,ab]
| cons a j n=>{
by_cases h:a∈D K r
{
have L:S r a∈i ↔ a∈c:=by{
have y:A r (S r a)=a:=by ext M;refine av (by simpa[A] using h.symm) (λV=>by simp[A,S]) M
change A r (S r a)∈c ⊓ D K r ↔ a∈c;rw[y];exact⟨λE=>E.1,λE=>⟨E,h⟩⟩}
simp only[ab,br,h,dO,↓reduceIte,a9,aI,aw h,aQ]
by_cases e:a∈c
{rw[aw e,aw (L.mpr e),aQ,aQ];exact n}
{rw[al e,al (λJ=>e (L.mp J))];unfold ab at n;omega}}
{have e:a ∉ c:=λaD=>h (x aD);simp only[ab,br,h,c3,cx,↓reduceIte,aI,al h,al e];unfold ab at n;omega}}}
exact ay d}
exact bd c (by omega) (bh c _ F)}
{simp only[x,↓reduceIte] at F;exact bd c (by omega) (eh c Q F)}}}
{rw[Z.2.2 (by omega),show P (0:W K r) (I.erase k)=0 by simp[P],ag];exact ap _}}
{rw[d7 Z.1 _ au,ag];exact ap _}}
{simp only[ah,↓reduceIte];exact ap _}}
lemma hB {r k m:ℕ}
 {f:ac (Fin (r+1)) K} (A:f.IsHomogeneous k) (x:∀E∈f.support,E (o r)<=m) (L:aN m f=0):
 aq (D K r) (k+1-m) f:=by{
rw[cy];apply (cn _ _ _).mpr;intro d i;have M:d (o r)< m:=by{
have N:=x d i;by_contra F;push Not at F;have y:d (o r)=m:=by omega
have u:aN m f≠0:=by{
intro G;have h:=au (coeff (ax.symm λc:Fin r=>d c.castSucc)) G;rw[bD,eL] at h;have n:ax.symm (bv (λc:Fin r=>(ax.symm λe:Fin r=>d e.castSucc) c) m)=d:=by ext c;refine av (by simp[y]) (λe=>by simp) c
rw[n] at h;exact(ar.mp i) h}
exact u L}
have j:=A (ar.mp i);rw[bf,bp _ _ (λ_=>by simp),bO] at j;have J:∑c∈af.filter (λc:Fin (r+1)=>c.val<r),d c=∑c:Fin r,d c.castSucc:=cE (λc H=>⟨c.val,(ad.mp H).2⟩) (λ_ _=>aB _) (λ_ _ _ _ z=>Fin.ext (by simpa using au Fin.val z)) (λe _=>⟨e.castSucc,by simp[e.2],by ext;rfl⟩) (λ_ _=>rfl);rw[J];simp at j;omega}
end
lemma hI {K:Type*} [aa K] {r:ℕ} (d:ae (u K (r+1))) (h:aj K (u K (r+1))) (c:z d h=0):aK d h=1:=by{
classical induction d with
| nil=>simp[aK]
| cons a j i=>{
rw[aI] at c
by_cases e:a∈h
{simp only[e,↓reduceIte,aQ] at c;simp only[aK,br,e,f4,c3,cx,↓reduceIte];exact i c}
{simp only[e,↓reduceIte] at c;omega}}}
section
variable {K:Type*} [bb K]
lemma is {r w e:ℕ} (ah:1<=e) (c:ae (u K (r+1))) (H:∀U∈c,U≠0) (am:z c (D K r)<=w) (h:W K r) (i:h∈Y (ab c) (w-z c (D K r)) (e-1)) (S:M h=0):M (O (aK c (D K r)) (P h))∈Y c w e:=by{
let m:=z c (D K r);let x:=O (aK c (D K r)) (P h);have E:M x=∑d:Fin (r+1),N d (O (aA d (aK c (D K r))) (P h)):=by{
rw[show x=O (aK c (D K r)) (P h) from rfl,fJ,e8,S,show P (0:W K r)=0 by funext I;simp[P],
 show O (aK c (D K r)) (0:W K (r+1))=0 by funext I;simp[O],aW]}
rw[E];have A:ca e (∑d:Fin (r+1),N d (O (aA d (aK c (D K r))) (P h))):=by{
intro I ak;simp only[aJ];refine bo λd _=>?_;simp only[N];split_ifs with hi
{rw[O,d7 i.1 _ (by rw[cS hi];have:=eb.mpr ⟨d,hi⟩;omega),ag,ag]}
{rfl}}
have n:w<e->(∑d:Fin (r+1),N d (O (aA d (aK c (D K r))) (P h)))=0:=by{
intro Q
by_cases k:m=0
{have o:aK c (D K r)=1:=hI c (D K r) k;funext I;simp[o,ju,O,N]}
{have G:h=0:=i.2.2 (by omega);rw[G];funext I;simp[P,O,N]}}
rw[bL c H];refine⟨A,n,λI ai=>⟨?_,λy al=>?_⟩⟩
{
by_cases Q:e<=w
{
simp only[aJ];refine IsHomogeneous.sum _ _ _ λd _=>?_;simp only[N];split_ifs with hi
{
simp only[O,P];split_ifs
{simp[a1]}
{
by_cases k:m=0
{
have ad:aA d (aK c (D K r))=0:=by{have o:aK c (D K r)=1:=hI c (D K r) k;rw[o,ju]}
simp[ad,a1]}
{
by_cases j:w-m<e-1
{simp[i.2.2 j,a1]}
{have Z:=gu d (gr c (D K r));have F:=dn (aR _ _ (i.2.1 (af.filter λT:Fin r=>T.castSucc∈I.erase d)));convert (b5 _ _).mul (Z.mul F) using 2;omega}}}}
{exact a1 _ _ _}}
{rw[n (by omega)];exact a1 _ _ _}}
{
by_cases J:w<e
{rw[n J];exact ap _}
{
by_cases j:w-m<e-1
{rw[i.2.2 j,show P (0:W K r)=0 by funext L;simp[P]];simp only[aJ,O,N,aM,ag,ite_self,g2];exact ap _}
{have V:=ix c (w-m) (e-1) h i y I;refine bd y ?_ V;dsimp[m] at j ⊢;omega}}}}
lemma li {r:ℕ} (c:ae (u K (r+1))) (e:Fin r):aN (z c (D K r)) (aA e.castSucc (aK c (D K r)))=0:=by{obtain⟨h,_,d⟩:=fW c;rw[gn,d,hs]}
set_option maxHeartbeats 800000 in
lemma iT [cR K] {r:ℕ} (k:ae (u K (r+1))) (eD:∀cJ∈k,cJ≠0) (w d:ℕ) (be:1<=d) (gm:(w:K)≠0)
 {α:W K (r+1)} (cQ:α∈Y k w d) (fV:M α=0):
 ∃(bB:ae (aj K (u K (r+1))×(u K (r+1)≃ₗ[K] u K (r+1))×W K r)),(∀t∈bB,U K t.1+1=r+1/\t.1.map (q t.2.1)=D K r/\z k t.1<=w/\t.2.2∈Y (ab (k.map (q t.2.1))) (w-z k t.1) (d-1)/\M t.2.2=0/\¬aS (ab (k.map (q t.2.1))) (w-z k t.1) (d-1) t.2.2)/\∃G∈Y k w (d-1),α=M G+(bB.map λt=>
 M (Q (q t.2.1.symm) (O (aK (k.map (q t.2.1)) (D K r)) (P t.2.2)))).sum/\(∀t∈bB,M (Q (q t.2.1.symm) (O (aK (k.map (q t.2.1)) (D K r)) (P t.2.2)))∈Y k w d):=by{
classical
by_cases fH:w<d
{exact⟨[],by simp,0,ap _,by rw[cQ.2.2 fH,a7,ic,k2,aW],by simp⟩}
have gN:=mg cQ;let bE:W K (r+1):=(w:K)⁻¹•bG α
have g8:M bE=α:=by have ak:=lE α gN;rw[fV,h3,aW] at ak;simp only[bE];rw[bU,ak,bu,b4 gm,bI]
have gq:ca (d-1) bE:=λI a8=>by{
simp only[bE,bi,bG,bg];rw[bo λe _=>?_,cb];split_ifs with T
{simp}
{rw[cQ.1 _ (by rw[dJ T];omega),ag,ag]}}
have fK:w<d-1->bE=0:=λc4=>by simp[bE,cQ.2.2 (by omega),h3]
have hk:∀I,I.card=d-1->(bE I).IsHomogeneous (w-(d-1)):=λI a8=>by{
simp only[bE,bi,bG,O,aJ,bg,bs]
have g3:(∑e:Fin (r+1),X e*(if e∈I then 0 else C (ah K e I)*α (insert e I))).IsHomogeneous (w-(d-1)):=by{
refine IsHomogeneous.sum _ _ _ λe _=>?_
by_cases T:e∈I
{simp[T,a1]}
{
rw[al T];by_cases bC:d<=w
{
exact(show 1+(0+(w-d))=w-(d-1) by omega) ▸ (ji K e).mul ((b5 (Fin (r+1)) (ah K e I)).mul
(aR k (w-d) (cQ.2.1 (insert e I))))}
{rw[cQ.2.2 (by omega),aM,ag,ag];exact a1 _ _ _}}}
exact(show 0+(w-(d-1))=w-(d-1) by omega) ▸ (b5 _ _).mul g3}
have gj:∀h:aj K (u K (r+1)),∀I,aq h (w-d+(r+1-U K h)-z k h) (bE I):=by{
intro h I;simp only[bE,bi,bG,O,aJ,bg,bs];refine bh h _ (bq _ λe _=>?_);unfold bg;by_cases T:e∈I
{simp[T]}
{rw[al T];exact bh h _ (bh h _ (bx k (w-d) h (cQ.2.1 _)))}}
have f1:∀(H:aj K (u K (r+1))) (cl:U K H+1=r+1) (c:u K (r+1)≃ₗ[K] u K (r+1)),H.map (q c)=D K r->(∀I E,E∈(Q (q c) bE I).support->E (o r)<=z k H)/\ai (z k H) (Q (q c) bE)=0:=by{
intro H cl c bv;have eF:=bW (q c) c.surjective k w d cQ
have dH:∀cJ∈k.map (q c),cJ≠0:=λcJ dS cE=>by obtain⟨aU,cW,rfl⟩:=ba.mp dS;exact eD aU cW (c.injective (by simpa using cE))
have aZ:z (k.map (q c)) (D K r)=z k H:=by rw[<-bv];exact bw c k H
have fz:∀h i,i∈(Q (q c) α h).support->i (o r)+1<=z k H:=by{
intro h i L;cases dE:z k H with
| zero=>{
exfalso;have b9:=bx (k.map (q c)) (w-d) (D K r) (eF.2.1 h);rw[show r+1-U K ↥(D K r)=1 by rw[show U K ↥(D K r)=r from bR (K:=K) r];omega,aZ,dE] at b9;rw[cy] at b9;have bC:=(cn _ _ _).mp b9 i L;have br:=aR _ _ (eF.2.1 h) (ar.mp L);rw[bf,bp _ _ (λ_=>by simp)] at br;have dm:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),i e<=∑e:Fin (r+1),i e:=gV (λ_=>ch _);simp at br;omega}
| succ bt=>{
have:=ex (show z (k.map (q c)) (D K r)=bt+1 by rw[aZ,dE]) eF h i L;omega}}
have e9:Q (q c) bE=(w:K)⁻¹•bG (Q (q c) α):=by simp only[bE,mD,lK]
have fs:∀I E,o r∈I->E∈(Q (q c) bE I).support->E (o r)+1<=z k H:=by{
intro I E bK cg;rw[e9] at cg;simp only[bi,bG,bg,bs] at cg
have x:E∈(∑e:Fin (r+1),X e*(C (ah K e I)*(if e∈I then 0 else Q (q c) α (insert e I)))).support:=by{
obtain⟨bN,bS,cN,a6,V⟩:=c9.mp (db _ _ cg);have:bN=0:=by by_contra bO;exact(ar.mp bS) (by rw[<-ds,coeff_C,al (Ne.symm bO)])
subst this;simp only[aQ] at V;subst V;have fX:(∑e:Fin (r+1),X e*(if e∈I then 0 else C (ah K e I)*Q (q c) α (insert e I)))=∑e:Fin (r+1),X e*(C (ah K e I)*(if e∈I then 0 else Q (q c) α (insert e I))):=aH rfl λe _=>by split_ifs<;>ring
rw[<-fX];exact a6}
obtain⟨e,_,df⟩:=fm.mp (fN x)
by_cases dr:e∈I
{simp[dr] at df}
{
have gc:e≠o r:=λak=>dr (ak ▸ bK)
simp only[dr,↓reduceIte] at df;obtain⟨bN,bS,cN,a6,rfl⟩:=c9.mp (db _ _ df)
have gK:bN (o r)=0:=by{
have:bN=bn e 1:=by by_contra bO;exact(ar.mp bS) (by rw[X,dj,al (Ne.symm bO)])
rw[this,cs (Ne.symm gc)]}
obtain⟨eh,eR,eu,eL,rfl⟩:=c9.mp (db _ _ a6)
have fD:eh (o r)=0:=by{
have:eh=0:=by by_contra bO;exact(ar.mp eR) (by rw[coeff_C,al (Ne.symm bO)])
rw[this];rfl}
have:=fz _ eu eL;simp[gK,fD];omega}}
refine⟨λI E cg=>?_,funext λI=>?_⟩
{
by_cases bK:o r∈I
{have:=fs I E bK cg;omega}
{
rw[e9] at cg
simp only[bi,bG,bg,bs] at cg
have x:E∈(∑e:Fin (r+1),X e*(if e∈I then 0 else C (ah K e I)*Q (q c) α (insert e I))).support:=by{
obtain⟨bN,bS,cN,a6,V⟩:=c9.mp (db _ _ cg);have gM:bN=0:=by by_contra bO;exact(ar.mp bS) (by rw[<-ds,coeff_C,al (Ne.symm bO)])
subst gM;simp only[aQ] at V;subst V;exact a6}
obtain⟨e,_,df⟩:=fm.mp (fN x)
by_cases dr:e∈I
{simp[dr] at df}
{
simp only[dr,↓reduceIte] at df
obtain⟨bN,bS,cN,a6,rfl⟩:=c9.mp (db _ _ df)
have ha:bN=bn e 1:=by by_contra bO;exact(ar.mp bS) (by rw[X,dj,al (Ne.symm bO)])
subst ha;obtain⟨eh,eR,eu,eL,rfl⟩:=c9.mp (db _ _ a6);have gZ:eh=0:=by by_contra bO;exact(ar.mp eR) (by rw[coeff_C,al (Ne.symm bO)])
subst gZ;simp only[aQ,dq];have hf:=fz (insert e I) eu eL
by_cases cH:e=o r
{subst cH;simp at hf ⊢;omega}
{simp[cs (Ne.symm cH)];omega}}}}
{
simp only[ai,aM]
rw[dx λE cg=>by have:=fs _ E (cD _ _) cg;omega,ag]}}
let fq:an (aj K (u K (r+1))):=
 af.filter λH=>U K H+1=r+1
let fr (dg:an (aj K (u K (r+1)))):Prop:=
 ∃(bB:ae (aj K (u K (r+1))×(u K (r+1)≃ₗ[K] u K (r+1))×W K r)) (G:W K (r+1)),(∀t∈bB,U K t.1+1=r+1/\t.1.map (q t.2.1)=D K r/\z k t.1<=w/\t.2.2∈Y (ab (k.map (q t.2.1))) (w-z k t.1) (d-1)/\M t.2.2=0/\¬aS (ab (k.map (q t.2.1))) (w-z k t.1) (d-1) t.2.2)/\(∀t∈bB,M (Q (q t.2.1.symm) (O (aK (k.map (q t.2.1)) (D K r)) (P t.2.2)))∈Y k w d)/\ca (d-1) G/\(w<d-1->G=0)/\(∀I,I.card=d-1->(G I).IsHomogeneous (w-(d-1)))/\(∀h:aj K (u K (r+1)),∀I,aq h (w-d+(r+1-U K h)-z k h) (G I))/\(∀(H:aj K (u K (r+1))) (cl:U K H+1=r+1) (c:u K (r+1)≃ₗ[K] u K (r+1)),H.map (q c)=D K r->(∀I E,E∈(Q (q c) G I).support->E (o r)<=z k H)/\ai (z k H) (Q (q c) G)=0)/\α=M G+(bB.map λt=>
 M (Q (q t.2.1.symm) (O (aK (k.map (q t.2.1)) (D K r)) (P t.2.2)))).sum/\(∀H∈dg,∀(cl:U K H+1=r+1),
 ∃c:u K (r+1)≃ₗ[K] u K (r+1),H.map (q c)=D K r/\∀I,aq (D K r) (w-(d-1)+1-z k H) (Q (q c) G I))
have gC:fr ∅:=⟨[],bE,by simp,by simp,gq,fK,hk,gj,f1,
 by simp[g8],λ_ ak=>(hX _ ak).elim⟩
have b2:∀(c:u K (r+1)≃ₗ[K] u K (r+1)) (bc:W K (r+1)) (dc i:ℕ),ca i bc->(∀I,I.card=i->(bc I).IsHomogeneous dc)->∀I,I.card=i->(Q (q c) bc I).IsHomogeneous dc:=by{
intro c bc dc i gH eg I _;simp only[Q,aJ,O];refine IsHomogeneous.sum _ _ _ λh _=>?_
by_cases e6:h.card=i
{
have dV:∀(dZ:ae (u K (r+1))) (dY:W K (r+1)),(∀j,∃bA:K,dY j=C bA)->∀j,∃bA:K,bm dZ dY j=C bA:=λdZ=>by{
induction dZ with
| nil=>exact λ_ ak=>ak
| cons v dZ g4=>{
intro dY ak j;change∃bA:K,(∑e:Fin (r+1),C (v e)*N e (bm dZ dY) j)=C bA
have gT:∀(dl:an (Fin (r+1))) (eA:Fin (r+1)->ac (Fin (r+1)) K),(∀e∈dl,∃bA:K,eA e=C bA)->∃bA:K,∑e∈dl,eA e=C bA:=λdl eA e4=>by{
induction dl using b3 with
| empty=>exact⟨0,by simp⟩
| insert a dl gx gO=>{
obtain⟨ey,eH⟩:=e4 a (cD a dl);obtain⟨ff,eO⟩:=gO λe T=>e4 e (ew T);exact⟨ey+ff,by rw[ce gx,eH,eO,bY]⟩}}
refine gT af _ λe _=>?_
by_cases fn:e∈j
{
obtain⟨bA,dW⟩:=g4 dY ak (j.erase e)
exact⟨v e*(ah K e (j.erase e)*bA),by simp only[N,fn,↓reduceIte,dW,aL]⟩}
{exact⟨0,by simp only[N,fn,↓reduceIte,ag,bH]⟩}}}
obtain⟨bA,dW⟩:=dV _ (b7 K (r+1)) (λj=>if aX:j=∅ then ⟨1,by simp[b7,aX]⟩ else ⟨0,by simp[b7,aX]⟩) I;change (aF (q c) (bc h)*bm ((h.sort (.<=·)).map λe=>(q c) (Z e 1)) (b7 K (r+1)) I).IsHomogeneous dc;rw[dW,bz];simpa using (b5 _ bA).mul (hG (q c) (eg h e6))}
{rw[gH h e6,bH,cq];exact a1 _ _ _}}
have gs:∀dg ⊆ fq,fr dg:=by{
intro dg;induction dg using b3 with
| empty=>intro _;exact gC
| insert H dg fg hi=>{
intro dm;obtain⟨bB,G,de,c6,bP,c4,ct,dd,dX,c2,c7⟩:=hi λaU cW=>dm (ew cW);have cl:U K H+1=r+1:=(ad.mp (dm (cD H dg))).2
have g9:∃v:u K (r+1),v ∉ H:=by by_contra fo;push Not at fo;have:H=⊤:=eV.mpr λaU _=>fo aU;rw[this,bF,a5] at cl;omega
obtain⟨gW,fU⟩:=g9;obtain⟨c,bv,_⟩:=e0 H cl gW fU;let n:=k.map (q c)
have dH:∀cJ∈n,cJ≠0:=λcJ dS cE=>by obtain⟨aU,cW,rfl⟩:=ba.mp dS;exact eD aU cW (c.injective (by simpa using cE))
have aZ:z n (D K r)=z k H:=by rw[<-bv];exact bw c k H
let m:=z k H;let cP:=Q (q c) G;obtain⟨dM,ea⟩:=dX H cl c bv
have fT:M G∈Y k w d:=by{
have:M G=α-(bB.map λt=>
 M (Q (q t.2.1.symm) (O (aK (k.map (q t.2.1)) (D K r)) (P t.2.2)))).sum:=by{rw[c2];abel}
rw[this];refine bQ _ cQ ?_;clear c2 c7 this
induction bB with
| nil=>simp
| cons t hr gp=>{
rw[a9,kY];exact aE _ (c6 t (by simp)) (gp (λaU cW=>de aU (by simp[cW])) (λaU cW=>c6 aU (by simp[cW])))}}
by_cases ef:m<=w
{
let cc:=aC m cP
have gg:∀cJ∈ab n,cJ≠0:=λcJ dS cE=>by obtain⟨hh,gl,rfl⟩:=ba.mp dS;obtain⟨gw,hg⟩:=co.mp gl;exact dH hh gw (by ext i;refine av (by simpa[az] using cf hg) (λe=>by simpa[S] using ao cE e) i)
have hm:cc∈Y (ab n) (w-m) (d-1):=by{
have eT:=d8 (q c) bP
have gz:ca (d-1) cc:=λI a8=>by show aN m (Q (q c) G (I.map am))=0;rw[eT _ (by rw[dh];exact a8),aY]
have e3:w-m<d-1->cc=0:=λdz=>by{
funext I;simp only[cc,aC,aM]
by_cases a4:I.card=d-1
{
by_cases cF:w<d-1
{simp only[cP];rw[c4 cF,cL,aM,aY]}
{exact dT (b2 c G (w-(d-1)) (d-1) bP ct _ (by simp[a4])) (by omega)}}
{show aN m (Q (q c) G (I.map am))=0;rw[eT _ (by rw[dh];exact a4),aY]}}
rw[bL (ab n) gg];refine⟨gz,e3,λI a4=>?_⟩
by_cases g1:d-1<=w-m
{
refine⟨by{
have hl:=b2 c G (w-(d-1)) (d-1) bP ct (I.map am) (by rw[dh];exact a4);exact(Nat.sub_right_comm w m (d-1)) ▸ gX (m:=m) hl},
λcX ho=>?_⟩
let h:aj K (u K (r+1)):=cX.map (A r);have hq:h<=D K r:=by rintro _ ⟨ht,_,rfl⟩;simp[az,A]
have gF:dp (A (K:=K) r):=λaU hn V=>by ext e;simpa[A] using ao V e.castSucc
have gG:U K h=U K cX:=cu gF cX
have gI:z n h=m+z (ab n) cX:=by have x:=fZ n cX;change z (ab n) cX+z n (D K r)=z n h at x;rw[aZ] at x;dsimp[m];omega
have ei:aq h (w-d+(r+1-U K ↥h)-z n h) (cP (I.map am)):=by{
simp only[cP,Q,aJ,O];refine bq _ λj _=>?_;have el:(h.map (q c.symm)).map (q c)=h:=by ext aU;simp[b0]
have x:=b6 (q c) (h.map (q c.symm)) _ (dd (h.map (q c.symm)) j)
rw[el,show U K (h.map (q c.symm))=U K h from cu c.symm.injective _,show z k (h.map (q c.symm))=z n h from by{rw[<-bw c k (h.map (q c.symm)),el]}] at x
rw[bz];exact bh h _ x}
have fM:=iM cX (by simpa[h] using ei) m
exact bd cX (by{rw[gG,gI];dsimp[m] at g1 ⊢;omega}) fM}
{rw[e3 (by omega)];exact⟨a1 _ _ _,λ_ _=>ap _⟩}}
have fF:M cc=0:=by{
have x:=f5 cP dM;rw[<-x,show M cP=Q (q c) (M G) from cj (q c) G];have eE:=bW (q c) c.surjective k w d fT
have g6:∀h i,i∈(Q (q c) (M G) h).support->i (o r)+1<=m:=by{
intro h i L;cases dE:m with
| zero=>{
exfalso;have b9:=bx n (w-d) (D K r) (eE.2.1 h);rw[show r+1-U K ↥(D K r)=1 by rw[show U K ↥(D K r)=r from bR (K:=K) r];omega,aZ,show z k H=0 from dE] at b9;rw[cy] at b9;have bC:=(cn _ _ _).mp b9 i L;have br:=aR _ _ (eE.2.1 h) (ar.mp L);rw[bf,bp _ _ (λ_=>by simp)] at br;have dm:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),i e<=∑e:Fin (r+1),i e:=gV (λ_=>ch _);simp at br;omega}
| succ bt=>{
have:=ex (show z n (D K r)=bt+1 by rw[aZ,show z k H=bt+1 from dE]) eE h i L;omega}}
funext I;exact dx λE cg=>by have:=g6 _ E cg;omega}
obtain⟨cv,d9,ee⟩:=fW n
have eP:∀(bc:W K (r+1)) (bt:ℕ) (J:u K (r+1)≃ₗ[K] u K (r+1)),ca (d-1) bc->(∀I,I.card=d-1->(bc I).IsHomogeneous (w-(d-1)))->(∀I,aq (D K r) (w-(d-1)+1-bt) (Q (q J) bc I))->(∀I E,E∈(Q (q J) bc I).support->E (o r)+1<=bt)/\ai bt (Q (q J) bc)=0:=by{
intro bc bt J e5 fR fy
have fc:∀I E,E∈(Q (q J) bc I).support->E (o r)+1<=bt:=λI E ax=>by{
by_cases a4:I.card=d-1
{
have cx:=b2 J bc (w-(d-1)) (d-1) e5 fR I a4
by_cases dz:w-(d-1)<bt
{
have br:=cx (ar.mp ax)
rw[bf,bp _ _ (λ_=>by simp)] at br;have:=dA (f:=λi=>E i) (λ_ _=>ch _) (aB (o r));simp at br;omega}
{
cases gf:bt with
| zero=>{
exfalso;have b9:=fy I;rw[gf,cy] at b9;have bC:=(cn _ _ _).mp b9 E ax;have br:=cx (ar.mp ax);rw[bf,bp _ _ (λ_=>by simp)] at br;have dm:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),E e<=∑e:Fin (r+1),E e:=gV (λ_=>ch _);simp at br;omega}
| succ f6=>{
have:=gY cx (by rw[<-cy];exact fy I) E ax;omega}}}
{rw[d8 (q J) e5 I a4] at ax;simp at ax}}
exact⟨λI E ax=>fc I E ax,funext λI=>by simp only[ai,aM];rw[dx λE ax=>by have:=fc _ E ax;omega,ag]⟩}
have fi:∀(bc:W K (r+1)) (bt:ℕ) (b8 cd:u K (r+1)≃ₗ[K] u K (r+1)),H.map (q b8)=D K r->H.map (q cd)=D K r->(∀I,aq (D K r) (w-(d-1)+1-bt) (Q (q b8) bc I))->∀I,aq (D K r) (w-(d-1)+1-bt) (Q (q cd) bc I):=by{
intro bc bt b8 cd x aD ei I
have cm:Q (q cd) bc=Q (b8.symm.trans cd).toLinearMap (Q (q b8) bc):=by rw[i2];congr 1;ext aU;simp
generalize Q (q b8) bc=ζ1 at cm ei;rw[cm];have gS:Q (b8.symm.trans cd).toLinearMap ζ1 I=∑j,aF (b8.symm.trans cd).toLinearMap (ζ1 j)*aV (b8.symm.trans cd).toLinearMap j I:=by unfold Q;simp only[aJ,O]
rw[gS];refine bq _ λj _=>?_;have fk:=b6 (b8.symm.trans cd).toLinearMap (D K r) _ (ei j)
have gJ:(D K r).map (b8.symm.trans cd).toLinearMap=D K r:=by{
have:(H.map (q b8)).map (b8.symm.trans cd).toLinearMap=H.map (q cd):=by ext aU;simp
rwa[x,aD] at this}
rw[gJ] at fk;rw[bz];exact bh _ _ fk}
by_cases ed:aS (ab n) (w-m) (d-1) cc
{
by_cases gv:d=1
{
have g0:cc=0:=by simpa[aS,gv] using ed
refine⟨bB,G,de,c6,bP,c4,ct,dd,dX,c2,λy di bD=>?_⟩;rcases dC.mp di with rfl | cU
{
refine⟨c,bv,λI=>?_⟩
by_cases a4:I.card=d-1
{
refine hB (b2 c G _ _ bP ct I a4) (dM I) ?_
by_cases bK:o r∈I
{
let aG:an (Fin r):=(I.erase (o r)).preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:insert (o r) (aG.map am)=I:=by ext i;refine av (by simp[bK]) (λe=>by simp only[aG,dC,bX,dK,cZ,a2,aO,jx];exact⟨λ⟨d,be,V⟩=>ck r V ▸ (a2.mp (cZ.mp be)).2,λT=>⟨e,cZ.mpr (a2.mpr ⟨aO e,T⟩),rfl⟩⟩) i
have:=ao ea aG;simp only[ai,aM,bM] at this;exact(gQ.mp this).resolve_left (by simp[ah,fe])}
{
let aG:an (Fin r):=I.preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:aG.map am=I:=by ext i;refine av (by simp[bK,aO]) (λe=>by simp only[aG,bX,dK,cZ];exact⟨λ⟨d,be,V⟩=>ck r V ▸ cZ.mp be,λT=>⟨e,cZ.mpr T,rfl⟩⟩) i
have:=ao g0 aG;simp only[cc,aC,aM,bM] at this;exact this}}
{rw[d8 (q c) bP I a4];exact ap _}}
{exact c7 y cU bD}}
{
simp only[aS,show d-1≠0 by omega,↓reduceIte] at ed
obtain⟨d1,fP,gi⟩:=ed;let aT:=cv⁻¹•d1
have bV:aT∈Y (ab n) (w-m) (d-2):=by have:=ay _ cv⁻¹ fP;rwa[show d-1-1=d-2 by omega] at this
let aI:W K (r+1):=O (aK n (D K r)) (P aT);let bk:W K (r+1):=M aI;let bT:W K (r+1):=Q (q c.symm) bk;let F:W K (r+1):=G-bT
have dw:bk=(∑e:Fin (r+1),N e (O (aA e (aK n (D K r))) (P aT)))+O (aK n (D K r)) (P (M aT)):=by simp only[bk,aI,fJ,e8]
have fp:ca (d-1) bk:=λI a8=>by{
rw[dw];simp only[bj,aJ,O]
rw[bo λe _=>by{
simp only[N];split_ifs with T
{simp only[O];rw[d7 bV.1 _ (by rw[cS T];have:=eb.mpr ⟨e,T⟩;omega),ag,ag]}
{rfl}}]
rw[aQ,d7 ((show d-2+1=d-1 by omega) ▸ c0 bV).1 _ (by omega),ag]}
have ft:w<d-1->bk=0:=λcF=>by{
by_cases c8:w-m<d-2
{
have ep:aT=0:=bV.2.2 c8
rw[show bk=M (O (aK n (D K r)) (P aT)) from rfl,ep,show P (0:W K r)=0 by funext j;simp[P],
 show O (aK n (D K r)) (0:W K (r+1))=0 by funext j;simp[O],a7]}
{
have eC:m=0:=by omega
have dV:aK n (D K r)=1:=hI n (D K r) (by rw[aZ];exact eC)
have f9:∀j,∃bA:K,P aT j=C bA:=λj=>by{
by_cases aX:o r∈j
{exact⟨0,by simp[P,aX]⟩}
{
let cr:=af.filter λe:Fin r=>e.castSucc∈j
by_cases g7:cr.card=d-2
{
have eg:=aR _ _ (bV.2.1 cr)
rw[show w-m-(d-2)=0 by omega] at eg;let dB:K:=coeff 0 (aT cr)
have hd:aT cr=C dB:=by{
calc aT cr=∑dc∈(aT cr).support,monomial dc (coeff dc (aT cr)):=ek (aT cr)
_=monomial 0 dB:=cw 0 (λi L bO=>absurd (by{have:=eg (ar.mp L);rw[bf,bp _ _ (λ_=>by simp)] at this;ext e;have fv:=dA (f:=λt=>i t) (λ_ _=>ch _) (aB e);simp only[ez,du,ci] at this;rw[this] at fv;exact iK fv}) bO) (λak=>by simp only[dB,fG.mp ak,bH])
_=C dB:=by rw[fd,Finsupp.prod_zero_index,ci]}
exact⟨dB,by simp only[P,aX,↓reduceIte];change a3 aP (aT cr)=C dB;rw[hd,eN]⟩}
{exact⟨0,by simp only[P,aX,↓reduceIte];change a3 aP (aT cr)=C 0;rw[bV.1 cr g7,bH,bH]⟩}}}
rw[show bk=M (P aT) by simp only[bk,aI,dV];congr 1;funext j;simp[O]];funext j;simp only[M,N,aJ,aM];refine bo λe _=>?_;split_ifs with T
{obtain⟨bA,dW⟩:=f9 (j.erase e);rw[dW,hs,ag]}
{rfl}}}
have gR:∀I,I.card=d-1->(bk I).IsHomogeneous (w-(d-1)):=by{
intro I a8;by_cases cF:d-1<=w
{
rw[dw];simp only[bj,aJ]
refine(IsHomogeneous.sum _ _ _ λe _=>?_).add ?_
{
simp only[N];split_ifs with T
{
simp only[O,P];split_ifs
{simp[a1]}
{
by_cases eC:m=0
{
have dV:aK n (D K r)=1:=hI n (D K r) (by rw[aZ];exact eC)
simp[dV,ju,a1]}
{
by_cases c8:w-m<d-2
{simp[bV.2.2 c8,a1]}
{convert (b5 _ _).mul ((gu e (gr n (D K r))).mul (dn (aR _ _ (bV.2.1 _)))) using 2;rw[aZ];omega}}}}
{exact a1 _ _ _}}
{
simp only[O,P];split_ifs
{simp[a1]}
{
by_cases dF:w-m<d-1
{
have er:M aT=0:=((show d-2+1=d-1 by omega) ▸ c0 bV).2.2 dF
simp[er,a1]}
{
have x:=gr n (D K r)
have aD:=dn (aR _ _ (((show d-2+1=d-1 by omega) ▸ c0 bV).2.1 (af.filter λaU:Fin r=>aU.castSucc∈I)));convert x.mul aD using 2;rw[aZ];dsimp[m] at dF ⊢;omega}}}}
{rw[ft (by omega)];exact a1 _ _ _}}
have eW:∀h:aj K (u K (r+1)),∀I,aq h (w-d+(r+1-U K h)+(if h<=D K r then 0 else 1)-z n h) (bk I):=by{
intro h I
by_cases c8:w-m<d-2
{
have ep:aT=0:=bV.2.2 c8
rw[show bk=M (O (aK n (D K r)) (P aT)) from rfl,ep,show P (0:W K r)=0 by funext j;simp[P],
 show O (aK n (D K r)) (0:W K (r+1))=0 by funext j;simp[O],a7,aM];exact ap _}
{
have hu:2<=d:=by omega
rw[dw];simp only[bj];refine gd h ?_ ?_
{
refine bd h ?_ (ix n (w-m) (d-2) aT bV h I)
rw[aZ];dsimp[m] at c8 ef ⊢;by_cases bC:h<=D K r<;>simp only[bC,↓reduceIte]<;>omega}
{
by_cases dF:w-m<d-1
{
have er:M aT=0:=((show d-2+1=d-1 by omega) ▸ c0 bV).2.2 dF
rw[er,show P (0:W K r)=0 by funext j;simp[P],show O (aK n (D K r)) (0:W K (r+1)) I=0 by simp[O]];exact ap _}
{
refine bd h ?_ (jK n (w-m) (d-1) (M aT) ((show d-2+1=d-1 by omega) ▸ c0 bV) h I)
rw[aZ];dsimp[m] at c8 ef dF ⊢;by_cases bC:h<=D K r<;>simp only[bC,↓reduceIte]<;>omega}}}}
have ga:aC m bk=cc:=by{
funext I;simp only[aC,dw,bj,aJ,fa,d2];rw[bo λe _=>?_,aQ]
{
have x:aN m (O (aK n (D K r)) (P (M aT)) (I.map am))=(cv•M aT) I:=by{have f2:=(fB n dH (w-m) (d-1) (M aT) ((show d-2+1=d-1 by omega) ▸ c0 bV)).2.2.2.2.2;obtain⟨f3,_,gy,_⟩:=f2;rw[O,fb,show m=m+0 by omega,en (by intro i L;have:=eo n (D K r) i L;rw[aZ] at this;exact this) (λi L=>dP (cC _ i L))];rw[aZ] at ee;rw[ee,eZ,aw rfl,<-dt];rfl}
rw[x,show aT=cv⁻¹•d1 from rfl,bU,bu,es d9,bI,gi]}
{
simp only[N];split_ifs with T
{
have cH:e≠o r:=by{intro V;subst V;simp[aO] at T}
let dU:Fin r:=⟨e.val,Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp e.2) (λak=>cH (Fin.ext ak))⟩;have gh:dU.castSucc=e:=Fin.ext rfl;rw[<-gh,cO,O]
have hc:∀i∈(aA dU.castSucc (aK n (D K r))).support,i (o r)<=m:=by{
intro i L
have dR:bn dU.castSucc 1+i∈(aK n (D K r)).support:=by rw[ar,eK] at L;exact ar.mpr λcE=>L (by rw[et i _,cE,cq])
have:=eo n (D K r) _ dR;rw[aZ] at this;simpa[cs (aO dU)] using this}
simp only[P];split_ifs
{simp[aY]}
{
rw[show m=m+0 by omega,en hc (λi L=>dP (cC _ i L))]
have e1:=li n dU;rw[aZ] at e1;rw[e1,cq,ag]}}
{simp[aY]}}}
have g2:ai m bk=0:=by{
funext I;simp only[ai,dw,bj,aJ,fa,d2,aM]
have aD:aN m (O (aK n (D K r)) (P (M aT)) (insert (o r) (I.map am)))=0:=by simp[O,P,aY]
rw[aD,aW,bo λe _=>?_,ag];simp only[N];split_ifs with T
{
by_cases cH:e=o r
{
subst cH;rw[cO,O]
have fQ:∀i∈(aA (o r) (aK n (D K r))).support,i (o r)< m:=by{
intro i L
have dR:bn (o r) 1+i∈(aK n (D K r)).support:=by rw[ar,eK] at L;exact ar.mpr (λcE=>L (by rw[et i _,cE,cq]))
have:=eo n (D K r) _ dR;rw[aZ] at this;simp at this;omega}
have fO:∀i∈(aA (o r) (aK n (D K r))*P aT ((insert (o r) (I.map am)).erase (o r))).support,i (o r)< m:=by{
intro i L;obtain⟨bN,bS,cN,a6,rfl⟩:=c9.mp (db _ _ L);simp only[P] at a6;split_ifs at a6
{simp at a6}
{have:=fQ bN bS;have:=cC _ cN a6;simp;omega}}
rw[dx fO,ag]}
{have f0:o r∈(insert (o r) (I.map am)).erase e:=a2.mpr ⟨Ne.symm cH,cD _ _⟩;simp[P,f0,aY,O]}}
{simp[aY]}}
have fw:ca (d-1) bT:=d8 (q c.symm) fp;have fI:w<d-1->bT=0:=λcF=>by simp[bT,ft cF,cL]
have fx:∀I,I.card=d-1->(bT I).IsHomogeneous (w-(d-1)):=λI a8=>
 b2 c.symm bk (w-(d-1)) (d-1) fp gR I a8
have hb:∀I i,i∈(bk I).support->i (o r)<=m:=λI i L=>by{
rw[dw] at L;rcases dD.mp (eB L) with x | aD
{
rw[aJ] at x;obtain⟨e,_,T⟩:=fm.mp (fN x)
simp only[N] at T;split_ifs at T
{
obtain⟨ey,eH,ff,eO,rfl⟩:=c9.mp (db _ _ T)
have fY:ey=0:=by by_contra bO;exact(ar.mp eH) (by rw[coeff_C,al (Ne.symm bO)])
subst fY;simp only[aQ];obtain⟨bN,bS,cN,a6,rfl⟩:=c9.mp (db _ _ eO);simp only[P] at a6;split_ifs at a6;simp at a6
have dR:bn e 1+bN∈(aK n (D K r)).support:=by rw[ar,eK] at bS;exact ar.mpr λcE=>bS (by rw[et bN _,cE,cq])
have da:=eo n (D K r) _ dR;rw[aZ] at da;have ev:=cC _ cN a6;simp only[dq,ev,aW]
by_cases cH:e=o r
{subst cH;simp at da;omega}
{simp[cs (Ne.symm cH)] at da;exact da}}
{simp at T}}
{
obtain⟨bN,bS,cN,a6,rfl⟩:=c9.mp (db _ _ aD)
simp only[P] at a6;split_ifs at a6;simp at a6;have da:=eo n (D K r) bN bS;rw[aZ] at da;have ev:=cC _ cN a6;simp[ev];exact da}}
have c3:ca (d-1) F:=λI a8=>by simp[F,bP I a8,fw I a8]
have dk:∀I,I.card=d-1->(F I).IsHomogeneous (w-(d-1)):=λI a8=>
 (ct I a8).sub (fx I a8)
have cp:Q (q c) F=cP-bk:=by rw[show F=G-bT from rfl,cT];congr 1;exact cY c.symm bk
have ec:∀I,aq (D K r) (w-(d-1)+1-m) (Q (q c) F I):=by{
intro I;by_cases a4:I.card=d-1
{
have d0:∀i∈(Q (q c) F I).support,i (o r)<=m:=λi L=>by{
rw[cp,cM,dN] at L;rcases dD.mp (eB L) with x | aD
{exact dM I i x}
{exact hb I i (by rwa[support_neg] at aD)}}
refine hB (b2 c F _ _ c3 dk I a4) d0 ?_
by_cases bK:o r∈I
{
let aG:an (Fin r):=(I.erase (o r)).preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:insert (o r) (aG.map am)=I:=by ext i;refine av (by simp[bK]) (λe=>by simp only[aG,dC,bX,dK,cZ,a2,aO,jx];exact⟨λ⟨d,be,V⟩=>ck r V ▸ (a2.mp (cZ.mp be)).2,λT=>⟨e,cZ.mpr (a2.mpr ⟨aO e,T⟩),rfl⟩⟩) i
have x:ai m (Q (q c) F)=0:=by rw[cp,d3,ea,g2,bJ]
have:=ao x aG;simp only[ai,aM,bM] at this;exact(gQ.mp this).resolve_left (by simp[ah,fe])}
{
let aG:an (Fin r):=I.preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:aG.map am=I:=by ext i;refine av (by simp[bK,aO]) (λe=>by simp only[aG,bX,dK,cZ];exact⟨λ⟨d,be,V⟩=>ck r V ▸ cZ.mp be,λT=>⟨e,cZ.mpr T,rfl⟩⟩) i
have c5:aC m (Q (q c) F)=0:=by rw[cp,eI,ga,bJ]
have:=ao c5 aG;simp only[aC,aM,bM] at this;exact this}}
{rw[d8 (q c) c3 I a4];exact ap _}}
have fu:∀y:aj K (u K (r+1)),U K y+1=r+1->y≠H->∀I,aq y (w-(d-1)+1-z k y) (bT I):=λy bD dO I=>by{
have dL:¬y.map (q c)<=D K r:=λbC=>dO (by{
have cm:=dy bC (by{rw[cu c.injective,bR];omega})
rw[<-bv] at cm;ext aU;have:=au (c aU∈·) cm;simp[b0] at this;exact this})
simp only[bT,Q,aJ,O];refine bq _ λj _=>?_;have x:=eW (y.map (q c)) j;rw[al dL,cu c.injective,bw c k y] at x;have aD:=b6 (q c.symm) (y.map (q c)) _ x;rw[show (y.map (q c)).map (q c.symm)=y by ext aU;simp[b0]] at aD;rw[bz];exact bh y _ (bd y (by omega) aD)}
refine⟨bB,F,de,c6,c3,λcF=>by simp[F,c4 cF,fI cF],dk,
 λh I=>by simp only[F,cM];refine gP h (dd h I) ?_;simp only[bT,Q,aJ,O];refine bq _ λj _=>?_;have x:=eW (h.map (q c)) j;rw[cu c.injective,bw c k h] at x;have aD:=b6 (q c.symm) (h.map (q c)) _ x;rw[show (h.map (q c)).map (q c.symm)=h by ext aU;simp[b0]] at aD;rw[bz];exact bh h _ (bd h (by by_cases bC:h.map (q c)<=D K r<;>simp only[bC,↓reduceIte]<;>omega) aD),
 λy bD J bZ=>by{
by_cases cm:y=H
{
subst cm
obtain⟨dz,eM⟩:=eP F m J c3 dk (fi F m c J bv bZ ec);exact⟨λI E ax=>by have:=dz I E ax;omega,eM⟩}
{
have gk:∀I,aq (D K r) (w-(d-1)+1-z k y) (Q (q J) bT I):=λI=>by{simp only[Q,aJ,O];refine bq _ λj _=>?_;have x:=b6 (q J) y _ (fu y bD cm j);rw[bZ] at x;rw[bz];exact bh _ _ x}
obtain⟨fE,gn⟩:=eP bT (z k y) J fw fx gk;obtain⟨eG,eS⟩:=dX y bD J bZ;refine⟨λI E ax=>?_,by simp[F,cT,d3,eS,gn]⟩;simp only[F,cT,cM] at ax;rw[dN] at ax;rcases dD.mp (eB ax) with x | aD
{exact eG I E x}
{have:=fE I E (by rwa[support_neg] at aD);omega}}},
 by rw[show M F=M G by rw[show F=G-bT from rfl,cA,show M bT=0 by change M (Q (q c.symm) (M aI))=0;rw[<-cj,d4],cB]];exact c2,
 λy di bD=>by{
rcases dC.mp di with rfl | cU
{exact⟨c,bv,ec⟩}
{
obtain⟨J,bZ,eQ⟩:=c7 y cU bD
have dO:y≠H:=λV=>fg (V ▸ cU);refine⟨J,bZ,λI=>?_⟩
rw[show Q (q J) F=Q (q J) G-Q (q J) bT by simp[F,cT],
 cM]
refine gP _ (eQ I) ?_;simp only[Q,aJ,O];refine bq _ λj _=>?_;have x:=b6 (q J) y _ (fu y bD dO j);rw[bZ] at x;rw[bz];exact bh _ _ x}}⟩}}
{
let cG:=cv⁻¹•cc;have dI:cG∈Y (ab n) (w-m) (d-1):=ay _ cv⁻¹ hm;have eY:M cG=0:=by rw[bU,fF,cb]
have fA:¬aS (ab n) (w-m) (d-1) cG:=by{
intro ej;apply ed
by_cases fl:d-1=0
{
simp only[aS,fl,↓reduceIte] at ej ⊢
have c5:cv⁻¹•cc=0:=ej;rw[smul_eq_zero] at c5;exact c5.resolve_left (inv_ne_zero d9)}
{
simp only[aS,fl,↓reduceIte] at ej ⊢
obtain⟨d1,gB,f4⟩:=ej;exact⟨cv•d1,ay _ cv gB,by rw[bU,f4,bu,es d9,bI]⟩}}
let aI:W K (r+1):=O (aK n (D K r)) (P cG);let bl:W K (r+1):=Q (q c.symm) aI;let F:W K (r+1):=G-bl
have gD:M bl∈Y k w d:=by{
rw[cj];have gb:z n (D K r)<=w:=by rw[aZ];exact ef
have fL:cG∈Y (ab n) (w-z n (D K r)) (d-1):=by rw[aZ];exact dI
have x:=is be n dH gb cG fL eY;have:=bW (q c.symm) c.symm.surjective n w d x;have f8:n.map (q c.symm)=k:=by simp[n,b1,cK]
rwa[f8] at this}
have a0:=fB n dH (w-m) (d-1) cG dI;rw[aZ] at a0
have eX:aC m aI=cc:=by{
obtain⟨f3,_,gy,_⟩:=a0.2.2.2.2.2;have:aN m (aK n (D K r))=C cv:=by rw[aZ] at ee;exact ee
funext I;simp only[aC,aI,O,fb]
rw[show m=m+0 by omega,en (by intro i L;have:=eo n (D K r) i L;rw[aZ] at this;exact this) (λi L=>dP (cC _ i L)),
 this,eZ,aw rfl,<-dt,show cG=cv⁻¹•cc from rfl,
 bi,bu,es d9,bI]}
have fj:ai m aI=0:=a0.2.2.2.2.2.choose_spec.2.2
refine⟨(H,c,cG)::bB,F,λt cx=>by rcases c1.mp cx with rfl | eJ;exact⟨cl,bv,ef,dI,eY,fA⟩;exact de t eJ,
 λt cx=>by rcases c1.mp cx with rfl | eJ;exact gD;exact c6 t eJ,
 λI a8=>by rw[show F I=G I-Q (q c.symm) aI I from rfl,bP I a8,d8 (q c.symm) a0.1 I a8,bJ],
 λcF=>by have fC:aI=0:=a0.2.1 (by omega);rw[show F=G-Q (q c.symm) aI from rfl,c4 cF,fC,cL,bJ],
 λI a8=>by simp only[F,cM];exact(ct I a8).sub (b2 c.symm aI (w-(d-1)) (d-1) a0.1 (λj aX=>by convert a0.2.2.1 j aX using 2;omega) I a8),
 λh I=>by{
simp only[F,cM];refine gP h (dd h I) ?_;have el:(h.map (q c)).map (q c.symm)=h:=by ext aU;simp[b0]
simp only[bl,Q,aJ,O];refine bq _ λj _=>?_
by_cases gE:w-m<d-1
{rw[show aI j=0 by simp[aI,dI.2.2 gE,P,O],bH,cq];exact ap _}
have x:=jK n (w-m) (d-1) cG dI (h.map (q c)) j;have aD:=b6 (q c.symm) (h.map (q c)) _ x;rw[el,aZ,show U K (h.map (q c))=U K h from cu c.injective _,show z n (h.map (q c))=z k h from bw c k h] at aD
rw[bz];exact bh h _ (bd h (by{
by_cases bC:h.map (q c)<=D K r
{
have hp:U K ↥h<=r:=by rw[<-cu c.injective h];exact(d6 bC).trans_eq (bR (K:=K) r)
simp only[bC,↓reduceIte];omega}
{simp only[bC,↓reduceIte];omega}}) aD)},
λy bD J bZ=>by{
by_cases cm:y=H
{
subst cm
have c3:ca (d-1) F:=λj aX=>by rw[show F j=G j-Q (q c.symm) aI j from rfl,bP j aX,d8 (q c.symm) a0.1 j aX,bJ]
have dk:∀j,j.card=d-1->(F j).IsHomogeneous (w-(d-1)):=λj aX=>
 (ct j aX).sub (b2 c.symm aI (w-(d-1)) (d-1) a0.1 (λcI dG=>by convert a0.2.2.1 cI dG using 2;omega) j aX)
have ec:∀I,aq (D K r) (w-(d-1)+1-m) (Q (q c) F I):=λI=>by{
by_cases a4:I.card=d-1
{
have cp:Q (q c) F=cP-aI:=by{rw[show F=G-bl from rfl,cT];congr 1;exact cY c.symm aI}
have d0:∀i∈(Q (q c) F I).support,i (o r)<=m:=λi L=>by{
rw[cp,cM,dN] at L;rcases dD.mp (eB L) with x | aD
{exact dM I i x}
{exact a0.2.2.2.1 I i (by rwa[support_neg] at aD)}}
refine hB (b2 c F _ _ c3 dk I a4) d0 ?_
by_cases bK:o r∈I
{
let aG:an (Fin r):=(I.erase (o r)).preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:insert (o r) (aG.map am)=I:=by ext i;refine av (by simp[bK]) (λe=>by simp only[aG,dC,bX,dK,cZ,a2,aO,jx];exact⟨λ⟨d,be,V⟩=>ck r V ▸ (a2.mp (cZ.mp be)).2,λT=>⟨e,cZ.mpr (a2.mpr ⟨aO e,T⟩),rfl⟩⟩) i
have x:ai m (Q (q c) F)=0:=by rw[cp,d3,ea,fj,bJ]
have:=ao x aG;simp only[ai,aM,bM] at this;exact(gQ.mp this).resolve_left (by simp[ah,fe])}
{
let aG:an (Fin r):=I.preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:aG.map am=I:=by ext i;refine av (by simp[bK,aO]) (λe=>by simp only[aG,bX,dK,cZ];exact⟨λ⟨d,be,V⟩=>ck r V ▸ cZ.mp be,λT=>⟨e,cZ.mpr T,rfl⟩⟩) i
have c5:aC m (Q (q c) F)=0:=by rw[cp,eI,eX,bJ]
have:=ao c5 aG;simp only[aC,aM,bM] at this;exact this}}
{rw[d8 (q c) c3 I a4];exact ap _}}
obtain⟨dz,eM⟩:=eP F m J c3 dk (fi F m c J bv bZ ec);exact⟨λI E ax=>by have:=dz I E ax;omega,eM⟩}
{
have dL:y.map (q c)≠D K r:=λV=>cm (by{rw[<-bv] at V;ext aU;have:=au (c aU∈·) V;simp[b0] at this;exact this})
have gA:∀I,aq y (w-(d-1)+1-z k y) (bl I):=λI=>by{
simp only[bl,Q,aJ,O];refine bq _ λj _=>?_;have x:=a0.2.2.2.2.1 (y.map (q c)) (by rw[cu c.injective];exact bD) dL j;have aD:=b6 (q c.symm) (y.map (q c)) _ x
rw[show (y.map (q c)).map (q c.symm)=y by ext aU;simp[b0],
 bw c k y] at aD
rw[bz];exact bh y _ (bd y (by omega) aD)}
have e7:∀I,aq (D K r) (w-(d-1)+1-z k y) (Q (q J) bl I):=λI=>by simp only[Q,aJ,O];refine bq _ λj _=>?_;have x:=b6 (q J) y _ (gA j);rw[bZ] at x;rw[bz];exact bh _ _ x
have fh:∀I E,E∈(Q (q J) bl I).support->E (o r)+1<=z k y:=λI E ax=>by{
have gU:=b2 J bl (w-(d-1)) (d-1) (d8 (q c.symm) a0.1) (λj aX=>b2 c.symm aI (w-(d-1)) (d-1) a0.1 (λcI dG=>by convert a0.2.2.1 cI dG using 2;omega) j aX) I
by_cases a4:I.card=d-1
{
have cx:=gU a4
by_cases dz:w-(d-1)<z k y
{
have br:=cx (ar.mp ax)
rw[bf,bp _ _ (λ_=>by simp)] at br;have:=dA (f:=λi=>E i) (λ_ _=>ch _) (aB (o r));simp at br;omega}
{
cases g5:z k y with
| zero=>{
exfalso;have b9:=e7 I;rw[g5,cy] at b9;have bC:=(cn _ _ _).mp b9 E ax;have br:=cx (ar.mp ax);rw[bf,bp _ _ (λ_=>by simp)] at br;have dm:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),E e<=∑e:Fin (r+1),E e:=gV (λ_=>ch _);simp at br;omega}
| succ f6=>{
have:=gY cx (by rw[<-cy];exact e7 I) E ax;omega}}}
{rw[d8 (q J) (d8 (q c.symm) a0.1) I a4] at ax;simp at ax}}
obtain⟨eG,eS⟩:=dX y bD J bZ;refine⟨λI E ax=>?_,funext λI=>?_⟩
{
simp only[F,cT,cM] at ax
rw[dN] at ax;rcases dD.mp (eB ax) with x | aD
{exact eG I E x}
{have:=fh I E (by rwa[support_neg] at aD);omega}}
{
have he:=ao (d3 (Q (q J) G) (Q (q J) bl) (m:=z k y)) I
rw[show Q (q J) F=Q (q J) G-Q (q J) bl from cT (q J) G bl,he,eS,aM,dQ,cz,eU];simp only[ai];rw[dx λE ax=>by have:=fh _ E ax;omega,ag]}}},
by rw[a9,kY,<-jv,show M F+M bl=M G by simp[F,cA]];exact c2,
λy di bD=>by{
rcases dC.mp di with rfl | cU
{
refine⟨c,bv,λI=>?_⟩
by_cases a4:I.card=d-1
{
have cp:Q (q c) F=cP-aI:=by{rw[show F=G-bl from rfl,cT];congr 1;exact cY c.symm aI}
have d0:∀i∈(Q (q c) F I).support,i (o r)<=m:=λi L=>by{
rw[cp,cM,dN] at L;rcases dD.mp (eB L) with x | aD
{exact dM I i x}
{exact a0.2.2.2.1 I i (by rwa[support_neg] at aD)}}
refine hB (b2 c F _ _ (λj aX=>by rw[show F j=G j-Q (q c.symm) aI j from rfl,bP j aX,d8 (q c.symm) a0.1 j aX,bJ]) (λj aX=>(ct j aX).sub (b2 c.symm aI _ _ a0.1 (λcI dG=>by convert a0.2.2.1 cI dG using 2;omega) j aX)) I a4) d0 ?_
by_cases bK:o r∈I
{
let aG:an (Fin r):=(I.erase (o r)).preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:insert (o r) (aG.map am)=I:=by ext i;refine av (by simp[bK]) (λe=>by simp only[aG,dC,bX,dK,cZ,a2,aO,jx];exact⟨λ⟨d,be,V⟩=>ck r V ▸ (a2.mp (cZ.mp be)).2,λT=>⟨e,cZ.mpr (a2.mpr ⟨aO e,T⟩),rfl⟩⟩) i
have x:ai m (Q (q c) F)=0:=by rw[cp,d3,ea,fj,bJ]
have:=ao x aG;simp only[ai,aM,bM] at this;exact(gQ.mp this).resolve_left (by simp[ah,fe])}
{
let aG:an (Fin r):=I.preimage aP (λ_ _ _ _ ak=>ck r ak)
have bM:aG.map am=I:=by ext i;refine av (by simp[bK,aO]) (λe=>by simp only[aG,bX,dK,cZ];exact⟨λ⟨d,be,V⟩=>ck r V ▸ cZ.mp be,λT=>⟨e,cZ.mpr T,rfl⟩⟩) i
have c5:aC m (Q (q c) F)=0:=by rw[cp,eI,eX,bJ]
have:=ao c5 aG;simp only[aC,aM,bM] at this;exact this}}
{
rw[d8 (q c) (λj aX=>by{rw[show F j=G j-Q (q c.symm) aI j from rfl,bP j aX,d8 (q c.symm) a0.1 j aX,bJ]}) I a4]
exact ap _}}
{
obtain⟨J,bZ,eQ⟩:=c7 y cU bD
have dO:y≠H:=λV=>fg (V ▸ cU)
have dL:y.map (q c)≠D K r:=λV=>dO (by{rw[<-bv] at V;ext aU;have:=au (c aU∈·) V;simp[b0] at this;exact this})
refine⟨J,bZ,λI=>?_⟩
rw[show Q (q J) F=Q (q J) G-Q (q J) bl by simp[F,cT],
 cM]
refine gP _ (eQ I) ?_;have f7:Q (q J) bl I=∑j,aF (q J) (Q (q c.symm) aI j)*aV (q J) j I:=by simp only[bl,Q,aJ,O]
rw[f7];refine bq _ λj _=>?_
have hj:aq y (w-(d-1)+1-z k y) (Q (q c.symm) aI j):=by{
have go:Q (q c.symm) aI j=∑cI,aF (q c.symm) (aI cI)*aV (q c.symm) cI j:=by unfold Q;simp only[aJ,O]
rw[go];refine bq _ λcI _=>?_;have aD:=a0.2.2.2.2.1 (y.map (q c)) (by rw[cu c.injective];exact bD) dL cI;have e2:=b6 (q c.symm) (y.map (q c)) _ aD
rw[show (y.map (q c)).map (q c.symm)=y by ext aU;simp[b0],
 bw c k y] at e2
rw[bz];exact bh y _ (bd y (by omega) e2)}
have x:=b6 (q J) y _ hj;rw[bZ] at x;rw[bz];exact bh _ _ x}}⟩}}
{
refine⟨bB,G,de,c6,bP,c4,ct,dd,dX,c2,λy di bD=>?_⟩;rcases dC.mp di with rfl | cU
{exact⟨c,bv,λI=>by rw[show w-(d-1)+1-m=0 by omega];exact dv _ _⟩}
{exact c7 y cU bD}}}}
obtain⟨bB,G,de,c6,bP,c4,ct,_,_,c2,c7⟩:=gs fq (Finset.Subset.refl _);refine⟨bB,de,G,?_,c2,c6⟩;rw[bL k eD];refine⟨bP,c4,λI a8=>⟨ct I a8,λH cl=>?_⟩⟩;obtain⟨c,bv,dd⟩:=c7 H (ad.mpr ⟨aB _,cl⟩) cl;have gL:G I=∑h,aF (q c.symm) (Q (q c) G h)*aV (q c.symm) h I:=by have ak:=ao (cY c G) I;rw[<-ak];simp only[Q,aJ,O]
rw[gL];refine bq _ λh _=>?_;have x:=b6 (q c.symm) (D K r) _ (dd h);rw[show (D K r).map (q c.symm)=H by rw[<-bv];ext aU;simp[b0]] at x;rw[bz];exact bh H _ x}
end
section
variable {K:Type*} [aa K]
lemma f2 {r:ℕ} (h:ae (u K (r+1))) (c:aj K (u K (r+1))) (j:Z (o r) (1:K)∈c) (d:u K r->Bool) (x:∀k,d k=true ↔ k≠0):z (((h.map (S r)).filter d).map (A r)) c=z h c:=by{
induction h with
| nil=>simp[bS]
| cons a M n=>{
have E:a-a (o r)•Z (o r) (1:K)=A r (S r a):=by ext F;refine av (by simp[A]) (λL=>by simp[A,S,aO]) F
have y:a∈c ↔ A r (S r a)∈c:=by rw[<-E];exact⟨λH=>bQ _ H (ay _ (a (o r)) j),λD=>by simpa using aE _ D (ay _ (a (o r)) j)⟩
simp only[a9,br]
by_cases e:S r a=0
{
have i:d (S r a)=false:=by{
cases G:d (S r a)
{rfl}
{exact absurd e ((x _).mp G)}}
have J:a∈c:=y.mpr (by rw[e,bH];exact ap c);simp only[i,cx,↓reduceIte,aI,aw J,aQ];exact n}
{have i:d (S r a)=true:=(x _).mpr e;simp only[i,↓reduceIte,a9,aI,y,n]}}}
lemma eT {r:ℕ} (v:u K r) (e:ae (u K r)) (w d:ℕ) {h:W K r} (c:h∈Y e w d):h∈Y (v::e) w d:=by{
refine⟨c.1,λI=>?_,c.2.2⟩;refine eR.mpr (λf j=>?_) (c.2.1 I);obtain⟨x,i,n,rfl⟩:=j;refine cl ⟨x.map ⟨Fin.succ,iZ _⟩,by simpa using i,?_,?_⟩
{refine top_unique (n.symm.le.trans (eR.mpr ?_));rintro _ ⟨⟨o,k⟩,rfl⟩;refine cl ⟨⟨o.succ,by simp[k]⟩,rfl⟩}
{simp[fI]}}
lemma ku {r w c:ℕ} {d e:ae (u K r)} (i:d.Perm e):HasCohom d w c ↔ HasCohom e w c:=by{
have j:Y d w c=Y e w c:=kZ i w c;have k:∀h,aS d w c h ↔ aS e w c h:=λh=>by simp only[aS];by_cases n:c=0<;>simp[n,kZ i]
simp only[HasCohom,j,k]}
lemma mT {r w c:ℕ} {j:ae (u K r)} (o:HasCohom j w c):c<=w:=by{
obtain⟨n,i,_,k⟩:=o;by_contra d;push Not at d;have h:n=0:=i.2.2 d;subst h;apply k;by_cases e:c=0
{simp[aS,e]}
{simp[aS,e];exact⟨0,ap _,a7⟩}}
end
lemma gk {K:Type*} [bb K] {r w c:ℕ} (d:ae (u K (r+1))) (V:∀P∈d,P≠0) (h:aj K (u K (r+1))) (A:U K h+1=r+1) (F:z d h=0):¬HasCohom d w c:=by{
rintro⟨j,N,_,O⟩;have k:∃v:u K (r+1),v ∉ h:=by by_contra o;push Not at o;have:h=⊤:=eV.mpr λx _=>o x;rw[this,bF,a5] at A;omega
obtain⟨H,k⟩:=k;obtain⟨e,G,_⟩:=e0 h A H k;have i:=bW (q e) e.surjective d w c N;have E:z (d.map (q e)) (D K r)=0:=by rw[<-G,bw,F]
have M:Q (q e) j=0:=by{
funext I;by_cases J:I.card=c
{
by_cases T:c<=w
{have L:=aR _ (w-c) (i.2.1 I);have n:=bx _ (w-c) (D K r) (i.2.1 I);rw[bR,E,show r+1-r=1 by omega,hr] at n;exact io L n (by omega)}
{rw[i.2.2 (by omega)]}}
{exact i.1 I J}}
have S:j=0:=by rw[<-cY e j,M,cL]
subst S;apply O;by_cases y:c=0
{simp[aS,y]}
{simp[aS,y];exact⟨0,ap _,a7⟩}}
lemma gE {p r w G:ℕ} [cV (cH p)] (ai:5<=p) (h:ae (u (g p) (r+1))) (ad:∀d∈h,d≠0) (ar:∀(e:ae (u (g p) r)),(∀d∈e,d≠0)->∀ag O,HasCohom (F (p-2) e) ag O->2*p*O<=2*ag+p*ak e) (i:aj (g p) (u (g p) (r+1))) (am:U (g p) i+1=r+1) (aD:z h i=1) (Y:2*w+p*ak h+4<2*p*G+p):¬HasCohom (F (p-2) h) w G:=by{
have ap:∃v∈h,v ∉ i:=by{
by_contra M;push Not at M;have:z h i=0:=by{
clear aD Y;induction h with
| nil=>simp[bS]
| cons a V y=>{
rw[aI,aw (M a (by simp)),aQ];exact y (λd n=>ad d (by simp[n])) (λd n=>M d (by simp[n]))}}
omega}
obtain⟨v,ah,W⟩:=ap;obtain⟨c,hperm⟩:∃c,h.Perm (v::c):=⟨h.erase v,kl ah⟩;have T:∀d∈c,d∈i:=by{
have af:z (v::c) i=1:=by{
have:z h i=z (v::c) i:=by simpa[z] using (by exact hperm.filter _ |>.length_eq)
omega}
rw[aI,al W] at af;have aq:z c i=0:=by omega
intro d n;by_contra aG;have:1<=z c i:=by{
clear aq hperm af;induction c with
| nil=>simp at n
| cons a V y=>{
rw[aI];rcases c1.mp n with rfl | aK
{simp[aG]}
{have:=y aK;omega}}}
omega}
obtain⟨j,N,aF⟩:=e0 i am v W;let e:ae (u (g p) r):=c.map (S r ∘ (q j));have P:∀d∈e,d≠0:=by{
intro d n au;obtain⟨k,E,rfl⟩:=ba.mp n;have H:j k∈D (g p) r:=by rw[<-N];exact⟨k,T k E,rfl⟩
exact ad k (hperm.symm.subset (by simp[E])) (j.injective (by{ext x;refine av (by simpa[az] using H) (λQ=>by simpa[S] using ao au Q) x}))}
have ab:(v::c).map (q j)=Z (o r) 1::e.map (A r):=by{
rw[a9,show (q j) v=Z (o r) 1 from aF];congr 1;simp only[e,b1];refine g7 λk E=>?_;have H:j k∈D (g p) r:=by rw[<-N];exact⟨k,T k E,rfl⟩
ext x;refine av (by simpa[A,az] using H) (λQ=>by simp[A,S]) x}
have ax:ak h=ak e+1:=by rw[ib hperm,<-c8 j (v::c),ab,mE]
intro aA;have ay:HasCohom (F (p-2) (Z (o r) 1::e.map (A r))) w G:=by{
rw[<-ab,<-bT];have aJ:HasCohom (F (p-2) (v::c)) w G:=(ku (by{
have aC:∀x (L J:ae (u (g p) (r+1))),L.Perm J->(F x L).Perm (F x J):=by{
intro x L J aH;induction aH with
| nil=>exact ei.nil
| cons a _ y=>simp only[ef];exact ei.append_left _ y
| swap a b V=>{
simp only[ef,<-kG];exact ei.append_right _ (by exact kf)}
| trans _ _ aE aB=>exact aE.trans aB}
exact aC (p-2) h (v::c) hperm})).mp aA
exact(jZ j _ _ _).mp aJ}
exact mh ai e P (ak e) (ar e P) (by rw[ax] at Y;nlinarith) ay}
lemma jF {p r w c:ℕ} [cV (cH p)] (bu:5<=p) (i:ae (u (g p) (r+1))) (ah:∀j∈i,j≠0) (ai:∀(E0:ae (u (g p) r)),(∀j∈E0,j≠0)->∀ad V,HasCohom (F (p-2) E0) ad V->2*p*V<=2*ad+p*ak E0) (bi:∀d:aj (g p) (u (g p) (r+1)),U (g p) d+1=r+1->2<=z i d) (aL:p ∣ w) (aM:2*w+p*ak i<2*p*c) (v:u (g p) (r+1)) (k:ae (u (g p) (r+1))) (E:i.Perm (v::k)) (bj:HasCohom (F (p-2) i) w c):HasCohom (F (p-2) k) w c:=by{
have W:v≠0:=ah v (E.symm.subset (by simp));have ax:∀j∈k,j≠0:=λj G=>ah j (E.symm.subset (by simp[G]));have ag:2*w+p*ak i+p<=2*p*c:=by{
obtain⟨bd,rfl⟩:=aL;have:2*bd+ak i<2*c:=by nlinarith
nlinarith}
have aP:(F (p-2) i).Perm (aD (p-2) v++F (p-2) k):=by{
have y:∀n (N M:ae (u (g p) (r+1))),N.Perm M->(F n N).Perm (F n M):=by{
intro n N M aK;induction aK with
| nil=>exact ei.nil
| cons a _ H=>simp only[ef];exact ei.append_left _ H
| swap a b bv=>simp only[ef,<-kG];exact ei.append_right _ kf
| trans _ _ bo aZ=>exact bo.trans aZ}
simpa[ef] using y (p-2) i (v::k) E}
have a4:HasCohom (aD (p-2) v++F (p-2) k) w c:=(ku aP).mp bj;have a2:∀t:ℕ,t<p-2->HasCohom (aD (t+1) v++F (p-2) k) w c->HasCohom (aD t v++F (p-2) k) w c:=by{
intro t bx ⟨aC,aA,bg,a3⟩;let e:=aD t v++F (p-2) k;have aU:∀j∈e,j≠0:=λj G=>by{
rcases di.mp G with y | Q
{rw[dg y];exact W}
{exact aX (p-2) ax j Q}}
have P:aC∈Y (v::e) w c:=by simpa[e,hY] using aA
have aJ:∀(d:aj (g p) (u (g p) (r+1))) (ar:U (g p) d+1=r+1) (L:v ∉ d) (h:u (g p) (r+1)≃ₗ[g p] u (g p) (r+1)),d.map (q h)=D (g p) r->h v=Z (o r) 1->(z e d<=w->¬HasCohom (ab (e.map (q h))) (w-z e d) c)/\(1<=c->z e d+1<=w->¬HasCohom (ab (e.map (q h))) (w-z e d-1) (c-1)):=by{
intro d ar L h aY T;let A:=z i d;have ap:2<=A:=bi d ar;have aO:z k d=A-1:=by{
have y:z i d=z (v::k) d:=by simpa[z] using (E.filter _).length_eq
rw[aI,al L] at y;omega}
have am:z e d=(p-2)*(A-1)+t:=by rw[show e=aD t v++F (p-2) k from rfl,bB,cN,al L,bc,aO];omega
let x:ae (u (g p) r):=ab (k.map (q h));have aQ:ab (e.map (q h))=F (p-2) x:=by{
have af:ab ((aD t v).map (q h))=[]:=by rw[fn,fz,show (q h) v=Z (o r) 1 from T,al (by simp[az])]
rw[show e=aD t v++F (p-2) k from rfl,eH,fD,af,fq,bT,dY]}
have au:∀j∈x,j≠0:=by{intro j G a5;obtain⟨bz,a1,rfl⟩:=ba.mp G;obtain⟨aN,aG⟩:=co.mp a1;obtain⟨bf,aB,rfl⟩:=ba.mp aN;exact ax bf aB (h.injective (by{ext n;refine av (by simpa[az] using cf aG) (λaT=>by simpa[S] using ao a5 aT) n}))}
have ay:ak x+2<=ak i+A:=by{
have y:=d1 (i.map (q h));rw[c8 h i,<-aY,bw] at y;have Q:ak x<=ak (ab (i.map (q h))):=by{
have aV:(i.map (q h)).Perm (h v::k.map (q h)):=by simpa[a9] using E.map (q h)
have a0:(ab (i.map (q h))).Perm x:=by{
have:=aV.filter (λj:u (g p) (r+1)=>decide (j∈D (g p) r));simp only[br,T,show Z (o r) (1:g p) ∉ D (g p) r by simp[az],
 c3,cx,↓reduceIte] at this
exact this.map (S r)}
rw[ib a0]}
omega}
rw[aQ];refine⟨λbs J=>?_,λaw bl J=>?_⟩
{
have:=ai x au _ _ J;have a8:2*(w-z e d)+p*ak x<2*p*c:=by{
have aR:2<=A:=ap;have O:2<=p:=by omega
have bC:(p-2)*(A-1)+t<=w:=by omega
zify [O,show 1<=A by omega,bs] at am ay ag ⊢;nlinarith}
omega}
{
have:=ai x au _ _ J;have a8:2*(w-z e d-1)+p*ak x<2*p*(c-1):=by{
have aR:2<=A:=ap;have O:2<=p:=by omega
have bq:z e d+1<=w:=bl;have aW:1<=c:=aw;rw[k7]
zify [O,show 1<=A by omega,bq,aW] at am ay ag ⊢
nlinarith}
omega}}
obtain⟨bn,P,a7,bm,a6,aH⟩:=kE e aU v W w c aJ P bg;refine⟨bn,P,a7,λaq=>a3 ?_⟩;have aw:1<=c:=by{
by_contra af;have bh:c=0:=by omega
subst bh;simp at aM}
simp only[aS,show c≠0 by omega,↓reduceIte] at aq ⊢;obtain⟨aF,be,bk⟩:=aq;refine⟨aF+bm,aE _ (eT v e w (c-1) be) a6,?_⟩;rw[b2,bk,aH];abel}
have bp:∀n:ℕ,n<=p-2->HasCohom (aD n v++F (p-2) k) w c:=by{
intro n bt;induction k':p-2-n generalizing n with
| zero=>{
have:n=p-2:=by omega
subst this;exact a4}
| succ bA H=>{
have y:=H (n+1) (by omega) (by omega);exact a2 n (by omega) y}}
simpa using bp 0 (ch _)}
lemma mF {p:ℕ} [cV (cH p)] (bX:7<=p):∀(r:ℕ) (d:ae (u (g p) r)),(∀h∈d,h≠0)->∀w e,HasCohom (F (p-2) d) w e->2*p*e<=2*w+p*ak d:=by{
intro r;induction r with
| zero=>{
intro d _ w e ⟨J,i,_,Q⟩;have ax:e=0:=by{
by_contra N;have:∀I:an (Fin 0),I.card≠e:=λI=>by rw[Subsingleton.elim I ∅,kz];exact Ne.symm N
have bF:J=0:=funext λI=>i.1 I (this I);subst bF;exact Q (by simp[aS,N];exact⟨0,ap _,a7⟩)}
subst ax;simp}
| succ r af=>{
intro d H w e aq;by_contra ay;push Not at ay;have b4:=H;have aE:p ∣ w:=by{
by_contra bW;have bG:(w:g p)≠0:=λM=>bW ((gs w p).mp M);have am:1<=e:=by{
by_contra N;have ax:e=0:=by omega
subst ax;simp at ay}
obtain⟨α,a9,ah,Q⟩:=aq;obtain⟨aF,aY,bR,bA,aV,bY⟩:=iT (F (p-2) d) (aX (p-2) H) w e am bG a9 ah;have bI:∃t∈aF,True:=by{
by_contra a6;push Not at a6;have bV:aF=[]:=by cases aF with | nil=>rfl | cons a b3=>exact(a6 a (by simp)).elim
rw[bV,ic,k2,aW] at aV;exact Q (by simp[aS,show e≠0 by omega];exact⟨bR,bA,aV.symm⟩)}
obtain⟨⟨c,j,aL⟩,ht_mem,_⟩:=bI;obtain⟨E,aG,_,bd,bh,a5⟩:=aY (c,j,aL) ht_mem;have bP:1<=z d c:=by{
by_contra N;push Not at N;have bk:z (F (p-2) d) c=0:=by rw[bc,show z d c=0 by omega,ag]
exact gk _ (aX (p-2) H) c E bk ⟨α,a9,ah,Q⟩}
have aO:ab ((F (p-2) d).map (q j))=F (p-2) (ab (d.map (q j))):=by rw[bT,dY]
have bO:∀h∈ab (d.map (q j)),h≠0:=by{intro h k M;obtain⟨aA,W,rfl⟩:=ba.mp k;obtain⟨aM,aC⟩:=co.mp W;obtain⟨aP,aJ,rfl⟩:=ba.mp aM;exact H aP aJ (j.injective (by{ext P;refine av (by simpa[az] using cf aC) (λV=>by simpa[S] using ao M V) P}))}
have be:HasCohom (F (p-2) (ab (d.map (q j)))) (w-(p-2)*z d c) (e-1):=by rw[<-aO];have O:=bc (p-2) d c;rw[O] at bd a5;exact⟨aL,bd,bh,a5⟩
have bo:=af _ bO _ _ be;have a1:=d1 (d.map (q j));rw[c8 j d,<-aG,bw] at a1;have b0:=mT be;have bq:(p-2)*z d c<=w:=by have:=(aY (c,j,aL) ht_mem).2.2.1;rwa[bc] at this
have bZ:1<=z d c:=bP
zify [show 2<=p by omega,am,bq] at a1 bo ay ⊢;nlinarith}
have a3:∀c:aj (g p) (u (g p) (r+1)),U (g p) c+1=r+1->2<=z d c:=by{
intro c E;by_contra aH;push Not at aH
by_cases N:z d c=0
{exact gk _ (aX (p-2) H) c E (by rw[bc,N,ag]) aq}
{
have G:z d c=1:=by omega
exact gE (by omega) d H af c E G (by omega) aq}}
have bN:∀c:aj (g p) (u (g p) (r+1)),U (g p) c+1=r+1->3<=z d c:=by{
intro c E;by_contra aH;push Not at aH;have L:z d c=2:=by have:=a3 c E;omega
have bv:∃v∈d,v ∉ c:=by{
by_contra a2;push Not at a2;have bp:∀(ar:ae (u (g p) (r+1))),(∀h∈ar,h∈c)->z ar c=0:=λar=>by{
induction ar with
| nil=>intro _;simp[bS]
| cons a ar bu=>intro a4;rw[aI,aw (a4 a (by simp)),aQ];exact bu (λh k=>a4 h (by simp[k]))}
have:z d c=0:=bp d a2;omega}
obtain⟨v,bU,n⟩:=bv;obtain⟨ad,hperm⟩:∃ad,d.Perm (v::ad):=⟨d.erase v,kl bU⟩;have au:=jF (by omega) d H af a3 aE ay v ad hperm aq;have bn:z ad c=1:=by have:=(hperm.filter (λh=>decide (h ∉ c))).length_eq;simp only[z] at L ⊢;rw[br,aw (by simp[n]),ct] at this;omega
have bi:ak ad<=ak d+1:=by rw[ib hperm];exact kd v ad
have aT:2*w+p*ak d+p<=2*p*e:=by{
obtain⟨aN,rfl⟩:=aE;have:2*aN+ak d<2*e:=by nlinarith
nlinarith}
exact gE (by omega) ad (λh k=>H h (hperm.symm.subset (by simp[k]))) af c E bn (by have:=nk p bi;nlinarith) au}
have am:1<=e:=by{
by_contra N;have ax:e=0:=by omega
subst ax;simp at ay}
have aT:2*w+p*ak d+p<=2*p*e:=by{
obtain⟨aN,rfl⟩:=aE;have:2*aN+ak d<2*e:=by nlinarith
nlinarith}
let v:u (g p) (r+1):=Z (o r) 1;have ai:v≠0:=λM=>by have:=ao M (o r);simp[v] at this
have bJ:¬HasCohom (aD (w+1) v++F (p-2) d) w e:=by{
let y:ae (u (g p) r):=(d.map (S r)).filter (λh=>decide (h≠0));have aB:∀h∈y,h≠0:=λh k=>cf (co.mp k).2;have b1:ak y<=ak d:=by simpa[y] using jk d
intro bs;have bf:∀J,J∈Y (aD (w+1) v++F (p-2) d) w e->J∈Y (aD (w+1) v++(F (p-2) y).map (A r)) w e:=by{
intro J i;rw[bL _ (by{
intro h k;rcases di.mp k with G | L
{rw[dg G];exact ai}
{obtain⟨aA,W,rfl⟩:=ba.mp L;intro M;exact aX (p-2) aB aA W (by ext V;simpa[A] using ao M V.castSucc)}})]
refine⟨i.1,i.2.2,λI _=>⟨aR _ _ (i.2.1 I),λc E=>?_⟩⟩
by_cases n:v∈c
{
have O:z (aD (w+1) v++(F (p-2) y).map (A r)) c=z (aD (w+1) v++F (p-2) d) c:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact f2 d c n _ (λ_=>gG)}
have:=bx _ (w-e) c (i.2.1 I);rwa[show r+1-U (g p) c=1 by omega,<-O] at this}
{
have:w+1<=z (aD (w+1) v++(F (p-2) y).map (A r)) c:=by{rw[bB,cN,al n];omega}
rw[show w-e+1-_=0 by omega];exact dv c _}}
have bK:Y (aD (w+1) v++F (p-2) d) w e=Y (aD (w+1) v++(F (p-2) y).map (A r)) w e:=by{
apply dk bf;intro J i;rw[bL _ (by{
intro h k;rcases di.mp k with G | L
{rw[dg G];exact ai}
{exact aX (p-2) H h L}})]
refine⟨i.1,i.2.2,λI _=>⟨aR _ _ (i.2.1 I),λc E=>?_⟩⟩
by_cases n:v∈c
{
have O:z (aD (w+1) v++F (p-2) d) c=z (aD (w+1) v++(F (p-2) y).map (A r)) c:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact(f2 d c n _ (λ_=>gG)).symm}
have:=bx _ (w-e) c (i.2.1 I);rwa[show r+1-U (g p) c=1 by omega,<-O] at this}
{
have:w+1<=z (aD (w+1) v++F (p-2) d) c:=by{rw[bB,cN,al n];omega}
rw[show w-e+1-_=0 by omega];exact dv c _}}
have bM:Y (aD (w+1) v++F (p-2) d) w (e-1)=Y (aD (w+1) v++(F (p-2) y).map (A r)) w (e-1):=by{
apply dk<;>intro J i
{
rw[bL _ (by{
intro h k;rcases di.mp k with G | L
{rw[dg G];exact ai}
{obtain⟨aA,W,rfl⟩:=ba.mp L;intro M;exact aX (p-2) aB aA W (by ext V;simpa[A] using ao M V.castSucc)}})]
refine⟨i.1,i.2.2,λI _=>⟨aR _ _ (i.2.1 I),λc E=>?_⟩⟩
by_cases n:v∈c
{
have O:z (aD (w+1) v++(F (p-2) y).map (A r)) c=z (aD (w+1) v++F (p-2) d) c:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact f2 d c n _ (λ_=>gG)}
have:=bx _ (w-(e-1)) c (i.2.1 I);rwa[show r+1-U (g p) c=1 by omega,<-O] at this}
{
have:w+1<=z (aD (w+1) v++(F (p-2) y).map (A r)) c:=by{rw[bB,cN,al n];omega}
rw[show w-(e-1)+1-_=0 by omega];exact dv c _}}
{
rw[bL _ (by{
intro h k;rcases di.mp k with G | L
{rw[dg G];exact ai}
{exact aX (p-2) H h L}})]
refine⟨i.1,i.2.2,λI _=>⟨aR _ _ (i.2.1 I),λc E=>?_⟩⟩
by_cases n:v∈c
{
have O:z (aD (w+1) v++F (p-2) d) c=z (aD (w+1) v++(F (p-2) y).map (A r)) c:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact(f2 d c n _ (λ_=>gG)).symm}
have:=bx _ (w-(e-1)) c (i.2.1 I);rwa[show r+1-U (g p) c=1 by omega,<-O] at this}
{
have:w+1<=z (aD (w+1) v++F (p-2) d) c:=by{rw[bB,cN,al n];omega}
rw[show w-(e-1)+1-_=0 by omega];exact dv c _}}}
obtain⟨J,i,ah,Q⟩:=bs;exact kS (dR (w+1)) y aB (ak y) (af y aB) (by nlinarith) ⟨J,bK ▸ i,ah,λaU=>Q (by simpa[aS,show e≠0 by omega,bM] using aU)⟩}
have bD:∀t:ℕ,HasCohom (aD t v++F (p-2) d) w e->HasCohom (aD (t+1) v++F (p-2) d) w e:=by{
intro t ⟨J,i,ah,Q⟩;let x:=aD t v++F (p-2) d;have bz:∀h∈x,h≠0:=λh k=>by{
rcases di.mp k with G | L
{rw[dg G];exact ai}
{exact aX (p-2) H h L}}
have bj:∀(c:aj (g p) (u (g p) (r+1))) (E:U (g p) c+1=r+1) (n:v ∉ c) (j:u (g p) (r+1)≃ₗ[g p] u (g p) (r+1)),c.map (q j)=D (g p) r->j v=Z (o r) 1->(z x c<=w->¬HasCohom (ab (x.map (q j))) (w-z x c) (e-1))/\(2<=e->z x c+1<=w->¬HasCohom (ab (x.map (q j))) (w-z x c-1) (e-2)):=by{
intro c E n j aG bQ;let aK:=z d c;have b2:3<=aK:=bN c E;have aZ:z x c=(p-2)*aK+t:=by{
have bg:z (aD t v) c=t:=by simp[z,mN,n]
rw[show x=aD t v++F (p-2) d from rfl,bB,bg,bc,nV]}
let T:ae (u (g p) r):=ab (d.map (q j));have aO:ab (x.map (q j))=F (p-2) T:=by{
have N:ab ((aD t v).map (q j))=[]:=by rw[fn,fz,show (q j) v=Z (o r) 1 from bQ,al (by simp[az])]
rw[show x=aD t v++F (p-2) d from rfl,eH,fD,N,fq,bT,dY]}
have a0:∀h∈T,h≠0:=by{intro h k M;obtain⟨aA,W,rfl⟩:=ba.mp k;obtain⟨aM,aC⟩:=co.mp W;obtain⟨aP,aJ,rfl⟩:=ba.mp aM;exact H aP aJ (j.injective (by{ext P;refine av (by simpa[az] using cf aC) (λV=>by simpa[S] using ao M V) P}))}
have a8:ak T+2<=ak d+aK:=by have G:=d1 (d.map (q j));rwa[c8 j d,<-aG,bw] at G
rw[aO];refine⟨λbC au=>?_,λbt bH au=>?_⟩
{
have:=af T a0 _ _ au;have bl:2*(w-z x c)+p*ak T<2*p*(e-1):=by zify [show 2<=p by omega,bC,am] at aZ a8 aT ⊢;nlinarith
omega}
{
have:=af T a0 _ _ au;have bl:2*(w-z x c-1)+p*ak T<2*p*(e-2):=by{
rw[k7]
zify [show 2<=p by omega,bH,bt] at aZ a8 aT ⊢;nlinarith}
omega}}
refine⟨J,eT v x w e i,ah,λaU=>Q ?_⟩;exact h9 x bz v ai w e am bj i aU}
have bE:∀P:ℕ,HasCohom (aD P v++F (p-2) d) w e:=by{
intro P;induction P with
| zero=>simpa using aq
| succ P bm=>exact bD P bm}
exact bJ (bE (w+1))}}
lemma go {K:Type*} [aa K] {r:ℕ} (d:W K (r+1)):G (Z (o r) (1:K)) d=0 ↔∀I,o r ∉ I->d I=0:=by{
rw[<-ev];constructor
{
intro c I h;have e:=ao c (insert (o r) I);simp only[N,cD,↓reduceIte,dX h,aM] at e;have i:ah K (o r) I*ah K (o r) I=1:=by simp[ah,<-cr,<-cJ,cI]
have:=au (C (ah K (o r) I)*·) e;rw[<-bk,<-aL,i,bV,bK,ag] at this;exact this}
{
intro c;funext I;simp only[N,aM];split_ifs with hl
{rw[c (I.erase (o r)) (ey _ _),ag]}
{rfl}}}
lemma fx {K:Type*} [aa K] {r:ℕ} (c:u K r≃ₗ[K] u K r) (d:u K r) (h:W K r):G (c d) (Q (q c) h)=0 ↔ G d h=0:=by{
constructor
{intro e;rw[show c d=(q c) d from rfl,<-gF] at e;have:=au (Q (q c.symm)) e;rwa[cY,cL] at this}
{intro e;rw[show c d=(q c) d from rfl,<-gF,e,cL]}}
set_option maxHeartbeats 800000 in
lemma mi {K:Type*} [bb K] [cR K] {r:ℕ} (d:ae (u K (r+1))) (bY:∀ay∈d,ay≠0) (h:u K (r+1)) (cw:h≠0) (w i:ℕ) (ce:1<=i) (db:∀(e:aj K (u K (r+1))) (aH:U K e+1=r+1) (aP:h ∉ e) (c:u K (r+1)≃ₗ[K] u K (r+1)),e.map (q c)=D K r->c h=Z (o r) 1->z d e+1<=w->¬HasCohom (ab (d.map (q c))) (w-z d e-1) (i-1))
 {aF:W K (r+1)} (cQ:aF∈Y (h::d) w i) (c8:G h aF=0) (c4:M aF∈Y d w (i+1)):
 ∃ch∈Y d w i,G h ch=0/\∃ao∈Y (h::d) w (i-1),G h ao=0/\ch=aF-M ao:=by{
classical
let cm:an (aj K (u K (r+1))):=
 af.filter λe=>U K e+1=r+1/\h ∉ e
let dO (aG:an (aj K (u K (r+1)))) (y:W K (r+1)):Prop:=
 ∀e∈aG,∀(aH:U K e+1=r+1) (aP:h ∉ e),∃c:u K (r+1)≃ₗ[K] u K (r+1),e.map (q c)=D K r/\c h=Z (o r) 1/\aC (z d e) (Q (q c) y)=0/\ai (z d e) (Q (q c) y)=0
suffices hstep:∀aG ⊆ cm,∃y∈Y (h::d) w i,G h y=0/\dO aG y/\∃ao∈Y (h::d) w (i-1),G h ao=0/\y=aF-M ao by{
obtain⟨y,aZ,aV,bg,ao,a5,a6,a0⟩:=hstep cm (Finset.Subset.refl _)
exact⟨y,iu d bY h cw w i aZ λe aH aP=>
 bg e (ad.mpr ⟨aB _,aH,aP⟩) aH aP,
 aV,ao,a5,a6,a0⟩}
intro aG;induction aG using b3 with
| empty=>{
intro _;exact⟨aF,cQ,c8,λ_ bt=>(hX _ bt).elim,0,ap _,bl h,by rw[a7,cB]⟩}
| insert e aG dy dc=>{
intro co;obtain⟨y,aZ,aV,bg,ao,a5,a6,a0⟩:=dc λaT bj=>co (ew bj);have⟨aH,aP⟩:=(ad.mp (co (cD e aG))).2;obtain⟨c,a2,aD⟩:=e0 e aH h aP;let x:=d.map (q c)
have bV:∀ay∈x,ay≠0:=λay bT V=>by obtain⟨aT,bj,rfl⟩:=ba.mp bT;exact bY aT bj (c.injective (by simpa using V))
have b7:∀ay∈c h::x,ay≠0:=λay bT=>by{
rcases c1.mp bT with rfl | dJ
{exact λV=>cw (c.injective (by simpa using V))}
{exact bV ay dJ}}
have bo:z x (D K r)=z d e:=by rw[<-a2];exact bw c d e
have bS:z (c h::x) (D K r)=z d e+1:=by rw[aI,aD,al (by simp[az]),bo];omega
let J:=Q (q c) y
have a8:J∈Y (c h::x) w i:=by have:=bW (q c) c.surjective (h::d) w i aZ;simpa[x,a9] using this
have dq:∀I,o r ∉ I->J I=0:=(go J).mp (by rw[<-aD];exact(fx c h y).mpr aV)
have bC:aC (z d e) J=0:=funext λI=>by simp only[aC,aM];rw[dq (I.map am) (by simp[aO]),aY]
have dv:M y=M aF:=by rw[a0,cA,d4,cB]
have br:M J∈Y x w (i+1):=by rw[show M J=Q (q c) (M y) from cj (q c) y,dv];exact bW (q c) c.surjective d w (i+1) c4
have cZ:∀F S,S∈(J F).support->S (o r)<=z d e:=ex bS a8
by_cases dV:w<z d e+1
{
have bG:ai (z d e) J=0:=funext λI=>by{
simp only[ai,aM]
by_cases dm:(insert (o r) (I.map am)).card=i
{
by_cases ci:w< i
{rw[a8.2.2 ci,aM,aY,ag]}
{rw[dT (aR _ _ (a8.2.1 _)) (by omega),ag]}}
{rw[a8.1 _ dm,aY,ag]}}
exact⟨y,aZ,aV,λk ax a4 be=>by{
rcases dC.mp ax with rfl | aX
{exact⟨c,a2,aD,bC,bG⟩}
{exact bg k aX a4 be}},
 ao,a5,a6,a0⟩}
have de:z d e+1<=w:=by omega
have bN:ai (z d e) J∈Y (ab x) (w-z d e-1) (i-1):=by have:=iF (c h::x) b7 bS a8;rw[show ab (c h::x)=ab x by simp[ab,aD,az]] at this;rwa[show w-z d e-1=w-z d e-1 from rfl] at this
have ck:M (ai (z d e) J)=0:=by{
have bt:=gH J cZ
have V:ai (z d e) (M J)=0:=by{
by_cases c5:w< i+1
{rw[br.2.2 c5];funext I;simp[ai,aY]}
{
exact fw (λF=>by{
have aN:=bx x (w-(i+1)) (D K r) (br.2.1 F);have dx:r+1-U K ↥(D K r)=1:=by rw[bR];omega
rw[dx,bo] at aN;exact bd (D K r) (by omega) aN}) (λF _=>aR _ _ (br.2.1 F)) br.1}}
rw[V] at bt;exact eU.mp bt.symm}
have bH:=db e aH aP c a2 aD de
by_cases dg:i=1
{
have bG:ai (z d e) J=0:=by{subst dg;simp only[gN] at bH bN;by_contra bc;exact bH ⟨_,bN,ck,by simpa[aS] using bc⟩}
exact⟨y,aZ,aV,λk ax a4 be=>by{
rcases dC.mp ax with rfl | aX
{exact⟨c,a2,aD,bC,bG⟩}
{exact bg k aX a4 be}},
 ao,a5,a6,a0⟩}
{
have cp:aS (ab x) (w-z d e-1) (i-1) (-ai (z d e) J):=by{by_contra bc;exact bH ⟨_,bP _ bN,by rw[cc,ck,bA],bc⟩}
simp only[aS,show i-1≠0 by omega,↓reduceIte] at cp;obtain⟨bF,dQ,dK⟩:=cp;obtain⟨dL,cH,cd,bE,dD,_⟩:=fB x bV (w-z d e-1) (i-2) bF dQ;obtain⟨aU,di,dn⟩:=fW x;let H:W K (r+1):=O (aK x (D K r)) (P bF);let n:W K (r+1):=aU⁻¹•N (o r) H;have df:G (Z (o r) (1:K)) n=0:=(go n).mpr λI E=>by simp[n,N,E]
have c6:ca (i-1) n:=λI c9=>by{
simp only[n,bi,N];split_ifs with E
{dsimp[H];rw[dL _ (by have:=cS E;have:=eb.mpr ⟨o r,E⟩;omega),ag,cb]}
{rw[cb]}}
have b8:∀k:aj K (u K (r+1)),U K k+1=r+1->k≠D K r->∀I,aq k (w-(i-1)+1-z x k) (n I):=by{
intro k ax bc I;rw[show n I=aU⁻¹•N (o r) H I from rfl,bs]
exact bh k _ (it k (o r) (λF=>
 bd k (by omega) (dD k ax bc F)) I)}
have dR:n∈Y (c h::x) w (i-1):=by{
rw[bL (c h::x) b7]
refine⟨c6,λdY=>by{
funext I;simp only[n,bi,N,aM]
by_cases E:o r∈I
{simp only[E,↓reduceIte];dsimp[H];rw[cH (by omega),aM,ag,cb]}
{simp only[E,↓reduceIte,cb]}},
 λI c9=>⟨by{
by_cases ci:w< i-1
{
have V:n I=0:=by{
simp only[n,bi,N];by_cases E:o r∈I
{simp only[E,↓reduceIte];dsimp[H];rw[cH (by omega),aM,ag,cb]}
{simp only[E,↓reduceIte,cb]}}
rw[V];exact a1 _ _ _}
{
by_cases E:o r∈I
{
simp only[n,bi,n0,bs,N,E,↓reduceIte]
dsimp[H];convert (b5 _ _).mul ((b5 _ _).mul (cd (I.erase (o r)) (by have:=cS E;have:=eb.mpr ⟨o r,E⟩;omega))) using 2
rw[bo];omega}
{
simp only[n,bi,n0,bs,N,E,↓reduceIte,ag]
exact a1 _ _ _}}},
λk ax=>by{
by_cases bm:k=D K r
{
rw[bm,cy];apply (cn _ _ _).mpr;intro S bn
by_cases E:o r∈I
{
simp only[n,bi,N,E,↓reduceIte] at bn
have bZ:∀(a:K) (bK:ac (Fin (r+1)) K) bD,bD∈(C a*bK).support->bD∈bK.support:=λa bK bD cu=>by rw[ar,c7] at cu;exact ar.mpr λV=>cu (by rw[V,ag])
have c3:S∈(C (ah K (o r) (I.erase (o r)))*H (I.erase (o r))).support:=by rw[bs] at bn;exact bZ _ _ _ bn
have b9:S∈(H (I.erase (o r))).support:=bZ _ _ _ c3;have dU:=bE _ S b9;have cg:=cd _ (by have:=cS E;have:=eb.mpr ⟨o r,E⟩;omega) (ar.mp b9);rw[bf,bp _ _ (λ_=>by simp),bO] at cg;have dd:∑ak∈af.filter (λak:Fin (r+1)=>ak.val<r),S ak=∑ak:Fin r,S ak.castSucc:=cE (λak a3=>⟨ak.val,(ad.mp a3).2⟩) (λ_ _=>aB _) (λ_ _ _ _ dz=>Fin.ext (by simpa using au Fin.val dz)) (λj _=>⟨j.castSucc,by simp[j.2],by ext;rfl⟩) (λ_ _=>rfl);simp at cg;rw[<-cy,dd,bS];omega}
{simp only[n,bi,N,E,↓reduceIte,cb] at bn;simp at bn}}
{
refine bd k ?_ (b8 k ax bm I)
have:z x k<=z (c h::x) k:=by rw[aI];omega
omega}}⟩⟩}
let A:=Q (q c.symm) n
have bM:A∈Y (h::d) w (i-1):=by{
have:=bW (q c.symm) c.symm.surjective (c h::x) w (i-1) dR;have dE:(c h::x).map (q c.symm)=h::d:=by simp[x,a9,b1,cK,c.symm_apply_apply]
rwa[dE] at this}
have cN:G h A=0:=by rw[<-fx c h A,aD,show Q (q c) A=n from cY c.symm n];exact df
let av:=y-M A
have dr:av∈Y (h::d) w i:=bQ _ aZ (by{have:=c0 bM;rwa[show i-1+1=i by omega] at this})
have dI:G h av=0:=by{
have dB:G h (-M A)=-G h (M A):=by funext I;simp[G,N]
rw[show av=y+-M A from dN _ _,cG,dB,aV,aQ];have dw:G h (M A)=-M (G h A):=by rw[cF,eX]
rw[dw,cN,a7,bA,bA]}
have cP:Q (q c) av=J-M n:=by simp only[av,J,A,cT,<-cj,show Q (q c) (Q (q c.symm) n)=n from cY c.symm n]
have cv:M n=-(aU⁻¹•N (o r) (M H)):=by simp only[n];rw[bU,f8,fg]
have dM:aC (z d e) (M n)=0:=by rw[cv];funext I;simp[aC,N,aO,aY]
have dF:ai (z d e) (M n)=ai (z d e) J:=by{
rw[cv]
have dS:∀F S,S∈(M H F).support->S (o r)<=z d e:=by{
intro F S bB;simp only[M,N] at bB;obtain⟨ak,_,a3⟩:=fm.mp (fN bB);split_ifs at a3
{
have cM:S∈(aA ak (H (F.erase ak))).support:=by{rw[ar,c7] at a3;exact ar.mpr λV=>a3 (by rw[V,ag])}
rw[ar,eK] at cM;have:=bE _ _ (ar.mpr λV=>cM (by rw[et S _,V,cq]));rw[bo] at this;by_cases cl:ak=o r
{subst cl;simp at this;omega}
{simp[cs (Ne.symm cl)] at this;exact this}}
{simp at a3}}
have dH:ai (z d e) (-(aU⁻¹•N (o r) (M H)))=-(aU⁻¹•ai (z d e) (N (o r) (M H))):=by funext I;simp only[ai,cz,bi,kr,dt,cO];ring
rw[dH]
have dl:ai (z d e) (N (o r) (M H))=aC (z d e) (M H):=by{
funext I;simp only[ai,aC,N,cD,↓reduceIte,dX (by simp[aO]:o r ∉ I.map am),cO]
have dW:ah K (o r) (I.map am)*ah K (o r) (I.map am)=1:=by simp[ah,<-cr,<-cJ,cI]
have du:ah K (o r) (I.map am)=(-1:K)^I.card:=by simp only[ah];rw[iz (λaT bj=>by obtain⟨da,_,rfl⟩:=bX.mp bj;exact gB da),dh]
rw[du,<-bk,<-aL,<-cr,<-cJ,cI];norm_num}
rw[dl,f5 H (by intro F S bB;have:=bE F S bB;omega)]
have c2:aC (z d e) H=aU•bF:=by funext I;simp only[aC,H,O,fb,bi];rw[<-bo,<-aW (z x (D K r)),en (eo x (D K r)) (λi ce=>dP (cC _ i ce)),dn,eZ,aw rfl,<-dt]
rw[c2,bU,bu,b4 di,bI,dK,eX]}
refine⟨av,dr,dI,λk ax a4 be=>?_,ao+A,aE _ a5 bM,by rw[cG,a6,cN,aW],
by simp only[av];rw[a0,b2];abel⟩
rcases dC.mp ax with rfl | aX
{
exact⟨c,a2,aD,by rw[cP,eI,bC,dM,bJ],
by rw[cP,d3,dF,bJ]⟩}
{
obtain⟨T,cf,dj,dk,cU⟩:=bg k aX a4 be
have ds:k.map (q c)≠D K r:=λbm=>dy (by{
rw[<-a2] at bm;have:k=e:=by ext aT;have:=SetLike.ext_iff.mp bm (c aT);simp[b0] at this;exact this
exact this ▸ aX})
have ct:M A∈Y (h::d) w i:=by have:=c0 bM;rwa[show i-1+1=i by omega] at this
have dG:∀I,aq k (w-i+1-z d k) (M A I):=λI=>by{
by_cases dp:w< i
{rw[ct.2.2 dp,aM];exact ap _}
{
rw[show M A=Q (q c.symm) (M n) from by rw[cj]]
simp only[Q,aJ,O];refine bq _ λL _=>?_;have aN:=hM (k.map (q c)) (λF=>b8 _ (by rw[cW];exact a4) ds F) L;have cL:=b6 (q c.symm) (k.map (q c)) _ aN;rw[show (k.map (q c)).map (q c.symm)=k by ext aT;simp[b0]] at cL;rw[bz];exact bh k _ (bd k (by rw[bw];omega) cL)}}
have cx:∀I,aq (D K r) (w-i+1-z d k) (Q (q T) (M A) I):=λI=>by simp only[Q,aJ,O];refine bq _ λL _=>?_;have aN:=b6 (q T) k _ (dG L);rw[cf] at aN;rw[bz];exact bh _ _ aN
have bv:=bW (q T) T.surjective (h::d) w i ct;have cX:aC (z d k) (Q (q T) (M A))=0:=fV cx (λF _=>aR _ _ (bv.2.1 F)) bv.1;have dA:ai (z d k) (Q (q T) (M A))=0:=fw cx (λF _=>aR _ _ (bv.2.1 F)) bv.1;refine⟨T,cf,dj,?_,?_⟩
{
rw[show Q (q T) av=Q (q T) y-Q (q T) (M A) by simp[av,cT],
eI,dk,cX,bJ]}
{
rw[show Q (q T) av=Q (q T) y-Q (q T) (M A) by simp[av,cT],
d3,cU,dA,bJ]}}}}}
set_option maxHeartbeats 800000 in
lemma ie {r c i:ℕ} [cV (cH 5)] (n:ae (u l (r+1))) (be:∀d∈n,d≠0) (bN:c4 n) (d0:2*5*i=2*c+5*ak n) (cd:∀(E0:ae (u l r)),(∀d∈E0,d≠0)->∀cn b3,HasCohom (F 3 E0) cn b3->2*5*b3<=2*cn+5*ak E0) (h:u l (r+1)) (bz:h ∉ aZ n)
 {α:W l (r+1)} (ax:α∈Y (F 3 n) c i) (cx:M α=0):
 ∃bG∈Y (F 3 n) c i,M bG=0/\G h bG=0/\∃aF∈Y (F 3 n) c (i-1),bG=α+M aF:=by{
have bY:h≠0:=λad=>bz (ad ▸ ap _)
have dk:1<=i:=by{
by_contra b9;have ct:i=0:=by omega
subst ct;have c9:ak n=0:=by omega
have bX:a0 n ⊤:=by have V:=dL be bN;have dO:=bN ⊤;simp[a0,aG,c9,bF,a5] at V dO ⊢;omega
exact bz (dE bX trivial)}
by_cases bH:∀j:aj l (u l (r+1)),U l j+1=r+1->h ∉ j->1<=z n j
swap
{
push Not at bH;obtain⟨j,ar,a2,dZ⟩:=bH
have du:α=0:=by{
obtain⟨H,bD,_⟩:=e0 j ar h a2;have bp:=bW (q H) H.surjective (F 3 n) c i ax
have dl:z ((F 3 n).map (q H)) (D l r)=0:=by rw[<-bD,bw,bc];omega
have db:Q (q H) α=0:=funext λI=>by{
by_cases cZ:I.card=i
{
by_cases cs:i<=c
{
have ce:=bx _ (c-i) (D l r) (bp.2.1 I)
rw[bR,dl,show r+1-r=1 by omega,hr] at ce;exact io (aR _ _ (bp.2.1 I)) ce (by omega)}
{rw[bp.2.2 (by omega)]}}
{exact bp.1 I cZ}}
rw[<-cY H α,db,cL]}
subst du;exact⟨0,ap _,a7,bl h,0,ap _,by simp[a7]⟩}
let E:=F 3 n;have bS:∀d∈E,d≠0:=aX 3 be
have cE:∃j:aj l (u l (r+1)),U l j+1=r+1/\h ∉ j:=by{
obtain⟨bf,hj0⟩:∃bf,h bf≠0:=by by_contra aI;push Not at aI;exact bY (funext aI)
let f:u l (r+1)→ₗ[l] l:=gL bf;refine⟨cg f,?_,λbs=>hj0 (fo.mp bs)⟩;have aI:=eu f
have cC:U l (e7 f)=1:=by have bX:e7 f=⊤:=eV.mpr λa _=>⟨(a*(h bf)⁻¹)•h,by simp[f,c5,inv_mul_cancel_right₀ hj0]⟩;rw[bX,bF,iS]
rw[cC,a5] at aI;omega}
obtain⟨cz,dy,dV⟩:=cE;obtain⟨e,_,aB⟩:=e0 cz dy h dV
have b0:G h α∈Y E (c+1) (i+1):=by{
have bJ:ca (i+1) (G h α):=λI bU=>by{
simp only[G];refine bo λaU _=>?_;simp only[N];split_ifs with hk
{rw[ax.1 _ (by have:=cS hk;omega),ag,ag]}
{simp}}
have a8:c+1< i+1->G h α=0:=λcs=>by rw[ax.2.2 (by omega),bl]
rw[bL E bS]
refine⟨bJ,a8,λI bU=>⟨by{
by_cases aQ:i<=c
{
simp only[G,aJ];refine IsHomogeneous.sum _ _ _ λaU _=>?_
simp only[N];split_ifs with hk
{convert (b5 _ _).mul ((b5 _ _).mul (aR E (c-i) (ax.2.1 _))) using 2;omega}
{rw[ag];exact a1 _ _ _}}
{rw[ax.2.2 (by omega),bl];exact a1 _ _ _}},
 λj ar=>by{
by_cases aQ:i<=c
{
simp only[G,aJ];refine bq _ λaU _=>?_
simp only[N];split_ifs with hk
{
refine bh j _ (bh j _ ?_)
have:=bx E (c-i) j (ax.2.1 (I.erase aU));exact bd j (by omega) this}
{rw[ag];exact ap _}}
{rw[ax.2.2 (by omega),bl];exact ap _}}⟩⟩}
have dc:M (G h α)=0:=by rw[cF,cx,bl,bA]
have dC:G h (G h α)=0:=da h α;let x:u l (r+1):=Z (o r) 1;have cm:x≠0:=λad=>by have:=ao ad (o r);simp[x] at this
let y:ae (u l (r+1)):=n.map (q e);let T:ae (u l r):=(y.map (S r)).filter (λd=>decide (d≠0));have br:∀d∈T,d≠0:=λd k=>cf (co.mp k).2
have bv:∀d∈y,d≠0:=λd k ad=>by obtain⟨aK,aA,rfl⟩:=ba.mp k;exact be aK aA (e.injective (by simpa using ad))
have cq:c4 y:=λdf=>by{
have:=bN (df.map (q e.symm))
rw[show n=y.map (q e.symm) by simp[y,b1,cK,e.symm_apply_apply],er e.symm y,
 cW] at this
exact this}
have dI:x ∉ aZ y:=by{
intro dt;apply bz;have b8:a0 y (aZ y):=fA bv cq
have dz:a0 n ((aZ y).map (q e.symm)):=by{
simp only[a0] at b8 ⊢;have c7:n=y.map (q e.symm):=by simp[y,b1,cK,e.symm_apply_apply]
conv_lhs=>rw[c7]
rw[er e.symm,cW];exact b8}
have dT:=dE dz;exact dT ⟨x,dt,by rw[show x=e h from aB.symm];exact e.symm_apply_apply h⟩}
have d6:ak T<ak n:=by have V:=lm bv cq dI;rw[show ak y=ak n from c8 e n] at V;simpa[T] using V
have c6:Q (q e) (G h α)∈
 Y (aD (c+2) x++(F 3 T).map (A r)) (c+1) (i+1):=by{
have V:Q (q e) (G h α)∈Y (aD (c+2) x++F 3 y) (c+1) (i+1):=by{
have bs:=bW (q e) e.surjective E (c+1) (i+1) b0;have aT:E.map (q e)=F 3 y:=by rw[show E=F 3 n from rfl,bT]
rw[aT] at bs
induction c+2 with
| zero=>simpa using bs
| succ t bI=>exact eT x _ (c+1) (i+1) bI}
rw[bL _ (by{
intro d k;rcases di.mp k with a6 | a4
{rw[dg a6];exact cm}
{
obtain⟨aK,aA,rfl⟩:=ba.mp a4;intro ad
exact aX 3 br aK aA (by ext bu;simpa[A] using ao ad bu.castSucc)}})]
refine⟨V.1,V.2.2,λI _=>⟨aR _ _ (V.2.1 I),λj ar=>?_⟩⟩
by_cases a3:x∈j
{
have bM:z (aD (c+2) x++(F 3 T).map (A r)) j=z (aD (c+2) x++F 3 y) j:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact f2 y j a3 _ (λ_=>gG)}
have:=bx _ ((c+1)-(i+1)) j (V.2.1 I);rwa[show r+1-U l j=1 by omega,<-bM] at this}
{
have:c+2<=z (aD (c+2) x++(F 3 T).map (A r)) j:=by{rw[bB,cN,al a3];omega}
rw[show (c+1)-(i+1)+1-_=0 by omega];exact dv j _}}
obtain⟨dx,_,cO,dN,_⟩:=iV (F 3 T) (aX 3 br) (dR (c+2)) c6;let B:=λd=>ai d (Q (q e) (G h α))
have dH:∀d,aC d (Q (q e) (G h α))=0:=λd=>funext λI=>by have dM:=(go _).mp (by rw[<-aB];exact(fx e h _).mpr dC);simp only[aC,aM];rw[dM (I.map am) (by simp[aO]),aY]
have ci:Q (q e) (G h α)=bE (c+1) (λ_=>0) B:=by rw[hK (c+1) _ dx];simp[dH,B]
have cp:=gx (c+1) (λ_=>0) B rfl;rw[<-ci,cj,dc,cL] at cp
have de:∀d ≤ c+1,M (B d)=0:=λd k=>by have:=au (ai d) cp.symm;simp only[fC,aw k,a7,cb,dQ,show ai d (0:W l (r+1))=0 by funext I;simp[ai,aY]] at this;exact eU.mp this
have cM:∀d ≤ c+1,∃aq∈Y (F 3 T) (c-d) (i-1),(c<d->aq=0)/\M aq=-B d:=by{
intro d k
by_cases dn:c<d
{exact⟨0,ap _,λ_=>rfl,by rw[a7];dsimp[B];rw[dN d k (by omega),bA]⟩}
{
have b7:aS (F 3 T) (c-d) i (-B d):=by{by_contra c2;have:=cd T br (c-d) i ⟨-B d,bP _ (by simpa[show c+1-d-1=c-d by omega] using cO d k),by rw[cc,de d k,bA],c2⟩;omega}
simp only[aS,show i≠0 by omega,↓reduceIte] at b7;obtain⟨aq,bO,bC⟩:=b7;exact⟨aq,bO,λaI=>by omega,bC⟩}}
choose aq bO hQw bC using cM
let aP:ℕ->W l r:=λd=>if aI:d<=c+1 then aq d aI else 0
let ay:=bE (c+1) (λ_=>0) aP;have bt:ay∈Y (aD (c+2) x++(F 3 T).map (A r)) (c+1) i:=hW (F 3 T) (aX 3 br) (dR (c+2)) (λ_=>0) aP (λ_ _=>ap _) (λd k=>by simp[aP,k,show c+1-d-1=c-d by omega,bO d k]) (λd k dn=>by simp[aP,k,hQw d k (by omega)]) (λct=>by omega)
have dF:ay∈Y (aD (c+2) x++F 3 y) (c+1) i:=by{
rw[bL _ (by{
intro d k;rcases di.mp k with a6 | a4
{rw[dg a6];exact cm}
{exact aX 3 bv d a4}})]
refine⟨bt.1,bt.2.2,λI _=>⟨aR _ _ (bt.2.1 I),λj ar=>?_⟩⟩
by_cases a3:x∈j
{
have bM:z (aD (c+2) x++F 3 y) j=z (aD (c+2) x++(F 3 T).map (A r)) j:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact(f2 y j a3 _ (λ_=>gG)).symm}
have:=bx _ ((c+1)-i) j (bt.2.1 I);rwa[show r+1-U l j=1 by omega,<-bM] at this}
{
have:c+2<=z (aD (c+2) x++F 3 y) j:=by{rw[bB,cN,al a3];omega}
rw[show (c+1)-i+1-_=0 by omega];exact dv j _}}
have dp:M ay=Q (q e) (G h α):=by{
rw[gx (c+1) (λ_=>0) aP rfl,ci];funext I;simp only[bE,aJ];refine aH rfl λd k=>?_;have aQ:d<=c+1:=by have:=ea.mp k;omega
simp[aP,aQ,bC d aQ,a7]}
have dw:G x ay=0:=(go _).mpr λI af=>by simp[ay,bE,aJ,O,P,N,af]
let aN:=Q (q e.symm) ay
have cQ:aN∈Y (aD (c+2) h++E) (c+1) i:=by{
have:=bW (q e.symm) e.symm.surjective _ (c+1) i dF
have aT:(aD (c+2) x++F 3 y).map (q e.symm)=aD (c+2) h++E:=by{
have cG:(q e.symm) x=h:=by change e.symm x=h;rw[show x=e h from aB.symm];exact e.symm_apply_apply h
rw[eH,fn,cG];congr 1;rw[bT];congr 1;simp[y,b1,cK,e.symm_apply_apply]}
rwa[aT] at this}
have c1:G h aN=0:=by rw[<-fx e h aN,show e h=x from aB,show Q (q e) aN=ay from cY e.symm ay];exact dw
have c3:M aN=G h α:=by rw[cj,dp,cY e (G h α)]
have dr:∀t:ℕ,t<=c+2->∃a9∈Y (aD t h++E) (c+1) i,G h a9=0/\M a9=G h α:=by{
intro t dD;induction cu:c+2-t generalizing t with
| zero=>{
have:t=c+2:=by omega
subst this;exact⟨aN,cQ,c1,c3⟩}
| succ cu cP=>{
obtain⟨a9,bZ,b6,bQ⟩:=cP (t+1) (by omega) (by omega);let J:=aD t h++E
have ck:∀d∈J,d≠0:=λd k=>by{
rcases di.mp k with a6 | a4
{rw[dg a6];exact bY}
{exact bS d a4}}
have cl:∀(j:aj l (u l (r+1))) (ar:U l j+1=r+1) (a2:h ∉ j) (H:u l (r+1)≃ₗ[l] u l (r+1)),j.map (q H)=D l r->H h=Z (o r) 1->z J j+1<=c+1->¬HasCohom (ab (J.map (q H))) (c+1-z J j-1) (i-1):=by{
intro j ar a2 H bD dm dW b4;let aq:=z n j;have dX:1<=aq:=bH j ar a2
have d7:z J j=3*aq+t:=by rw[show J=aD t h++E from rfl,bB,cN,al a2,bc];omega
let bi:=ab (n.map (q H))
have ds:ab (J.map (q H))=F 3 bi:=by{
have b9:ab ((aD t h).map (q H))=[]:=by rw[fn,fz,show (q H) h=Z (o r) 1 from dm,al (by simp[az])]
rw[show J=aD t h++E from rfl,eH,fD,b9,fq,show E=F 3 n from rfl,bT,dY]}
have dB:∀d∈bi,d≠0:=λd k ad=>by{
obtain⟨aK,aA,rfl⟩:=ba.mp k;obtain⟨dG,dh⟩:=co.mp aA;obtain⟨dP,cD,rfl⟩:=ba.mp dG
exact be dP cD (H.injective (by{ext aU;refine av (by simpa[az] using cf dh) (λbu=>by simpa[S] using ao ad bu) aU}))}
have d3:ak bi+2<=ak n+aq:=by have V:=d1 (n.map (q H));rwa[c8 H n,<-bD,bw] at V
rw[ds] at b4;have:=cd bi dB _ _ b4;omega}
have bn:a9∈Y (h::J) (c+1) i:=by simpa[J,hY] using bZ
have cX:M a9∈Y J (c+1) (i+1):=by{
rw[bQ];clear bZ bn cl b6 bQ dD cu ck
induction t with
| zero=>simpa[J] using b0
| succ d8 bI=>exact eT h _ (c+1) (i+1) bI}
obtain⟨dK,bn,cy,d2,_,_,dU⟩:=mi J ck h bY (c+1) i dk cl bn b6 cX;exact⟨dK,bn,cy,by rw[dU,cA,bQ,d4,cB]⟩}}
obtain⟨bm,cv,cU,dq⟩:=dr 0 (ch _);simp only[kp,fq] at cv;let aV:=Q (q e) bm;have bj:aV∈Y (E.map (q e)) (c+1) i:=bW (q e) e.surjective E (c+1) i cv;have dA:∀I,o r ∉ I->aV I=0:=(go _).mp (by rw[<-aB];exact(fx e h bm).mpr cU);let L:=bg (o r) aV
have dS:L∈Y (E.map (q e)) c (i-1):=by{
have bJ:ca (i-1) L:=λI bU=>by{
simp only[L,bg];split_ifs with af
{rfl}
{rw[bj.1 _ (by rw[dJ af];omega),ag]}}
have a8:c< i-1->L=0:=λcs=>by funext I;simp[L,bg,bj.2.2 (by omega)]
have cT:∀d∈E.map (q e),d≠0:=λd k ad=>by obtain⟨aK,aA,rfl⟩:=ba.mp k;exact bS aK aA (e.injective (by simpa using ad))
rw[bL _ cT]
refine⟨bJ,a8,λI bU=>⟨by{
by_cases aQ:i-1<=c
{
simp only[L,bg];split_ifs with af
{exact a1 _ _ _}
{convert (b5 _ _).mul (aR _ _ (bj.2.1 _)) using 2;omega}}
{rw[a8 (by omega)];exact a1 _ _ _}},
 λj ar=>by{
by_cases aQ:i-1<=c
{
simp only[L,bg];split_ifs with af
{exact ap _}
{
refine bh j _ ?_
have:=bx _ ((c+1)-i) j (bj.2.1 (insert (o r) I));exact bd j (by omega) this}}
{rw[a8 (by omega)];exact ap _}}⟩⟩}
have dj:N (o r) L=aV:=by{
funext I;by_cases af:o r∈I
{
simp only[N,L,bg,af,↓reduceIte,ey,eQ af]
have dd:ah l (o r) (I.erase (o r))*ah l (o r) (I.erase (o r))=1:=by simp[ah,<-cr,<-cJ,cI]
rw[<-bk,<-aL,dd,bV,bK]}
{simp only[N,af,↓reduceIte];exact(dA I af).symm}}
let aF:=Q (q e.symm) L
have cw:aF∈Y E c (i-1):=by{
have:=bW (q e.symm) e.symm.surjective _ c (i-1) dS;have aT:(E.map (q e)).map (q e.symm)=E:=by simp[b1,cK]
rwa[aT] at this}
refine⟨α+M aF,aE _ ax (by{have:=c0 cw;rwa[show i-1+1=i by omega] at this}),
by rw[b2,cx,d4,aW],?_,aF,cw,rfl⟩
rw[<-fx e h (α+M aF),aB,<-ev,fM,eJ,<-cj,show Q (q e) aF=L from cY e.symm L,<-eX (N (o r) (M L)),<-f8,dj,show M aV=Q (q e) (M bm) from cj (q e) bm,dq,ev,show (Z (o r) (1:l))=(q e) h from aB.symm,<-gF,add_neg_cancel]}
lemma ns {r d i:ℕ} [cV (cH 5)] (c:ae (u l (r+1))) (H:∀h∈c,h≠0) (am:c4 c) (aZ:2*5*i=2*d+5*ak c) (aJ:1<=i) (ay:∀(E0:ae (u l r)),(∀h∈E0,h≠0)->∀V Z,HasCohom (F 3 E0) V Z->2*5*Z<=2*V+5*ak E0) (aq:∀ah:aj l (u l (r+1)),U l ah+1=r+1->2<=z c ah)
 {α:W l (r+1)} (aO:α∈Y (F 3 c) (d+1) i) (aN:M α=0):
 ∃(o:ae (aj l (u l (r+1))×(u l (r+1)≃ₗ[l] u l (r+1))×W l r)),(∀t∈o,U l t.1+1=r+1/\t.1.map (q t.2.1)=D l r/\z c t.1=2/\5<=d/\ak (ab (c.map (q t.2.1)))=ak c/\t.2.2∈Y (F 3 (ab (c.map (q t.2.1)))) (d-5) (i-1)/\M t.2.2=0/\¬aS (F 3 (ab (c.map (q t.2.1)))) (d-5) (i-1) t.2.2)/\∃L∈Y (F 3 c) (d+1) (i-1),α=M L+(o.map λt=>
 M (Q (q t.2.1.symm) (O (aK ((F 3 c).map (q t.2.1)) (D l r)) (P t.2.2)))).sum:=by{
have ar:((d+1:ℕ):l)≠0:=by intro k;have aV:=(gs (d+1) 5).mp k;omega
obtain⟨o,aw,L,ap,aQ,_⟩:=iT (F 3 c) (aX 3 H) (d+1) i aJ ar aO aN;refine⟨o,λt au=>?_,L,ap,aQ⟩;obtain⟨ad,y,aF,A,ag,x⟩:=aw t au;have aP:z (F 3 c) t.1=3*z c t.1:=bc 3 c t.1;rw[aP] at aF A x;have aM:ab ((F 3 c).map (q t.2.1))=F 3 (ab (c.map (q t.2.1))):=by rw[bT,dY]
rw[aM] at A x;have N:∀h∈ab (c.map (q t.2.1)),h≠0:=λh G k=>by{obtain⟨E,J,rfl⟩:=ba.mp G;obtain⟨aE,aL⟩:=co.mp J;obtain⟨aB,aC,rfl⟩:=ba.mp aE;exact H aB aC (t.2.1.injective (by{ext al;refine av (by simpa[az] using cf aL) (λax=>by simpa[S] using ao k ax) al}))}
have aW:ak (ab (c.map (q t.2.1)))+2<=ak c+z c t.1:=by have j:=d1 (c.map (q t.2.1));rwa[c8 t.2.1 c,<-y,bw] at j
have aY:=ay _ N _ _ ⟨t.2.2,A,ag,x⟩;have aU:=aq t.1 ad;have n:z c t.1=2:=by omega
have aD:ak (ab (c.map (q t.2.1)))=ak c:=by{
have:=d1 (c.map (q t.2.1));rw[c8 t.2.1 c,<-y,bw,n] at this;have a0:ak c<=ak (ab (c.map (q t.2.1))):=by{
have T:c4 (c.map (q t.2.1)):=λe=>by{
have:=am (e.map (q t.2.1.symm));have j:=er t.2.1 c (e.map (q t.2.1.symm));have aH:(e.map (q t.2.1.symm)).map (q t.2.1)=e:=by ext E;simp[b0]
rw[aH] at j;rw[j];have aA:U l ↥(e.map (q t.2.1.symm))=U l ↥e:=cW t.2.1.symm e;rwa[aA] at this}
have ai:=hN T;have j:=dL (λh G k=>by obtain⟨E,J,rfl⟩:=ba.mp G;exact H E J (t.2.1.injective (by simpa using k))) T;have aT:=dL N ai;have aR:(ab (c.map (q t.2.1))).length+z c t.1=c.length:=by{
have af:=dW (c.map (q t.2.1)) (D l r);have aI:aG (c.map (q t.2.1)) (D l r)=(ab (c.map (q t.2.1))).length:=by simp[ab,aG]
rw[aI,<-y,bw,h6] at af;exact af}
rw[c8 t.2.1 c] at j;omega}
omega}
refine⟨ad,y,n,by omega,aD,?_,ag,?_⟩
{simpa[n,show d+1-3*2=d-5 by omega] using A}
{simpa[n,show d+1-3*2=d-5 by omega] using x}}
lemma ln {p c:ℕ} [cV (cH p)] (e:W (g p) c):coeff (ax.symm λ_:Fin c=>p-1) (M e af)=0:=by{
have j:cH p:=Fact.out;simp only[M,fQ];refine bo λi _=>?_;simp only[N,aB,↓reduceIte,c7,eK];have d:(p-1:ℕ)+1=p:=by have:=j.two_le;omega
have h:(ax.symm λ_:Fin c=>p-1:Fin c→₀ℕ) i=p-1:=rfl;rw[h,show ((p-1:ℕ):g p)+1=((p-1+1:ℕ):g p) by push_cast;rfl,d,ZMod.natCast_self,ag,ag]}
section
variable {K:Type*} [aa K]
lemma lA {H d:ℕ} (e:ae (u K H)) (I:an (Fin (F d e).length)):∃s:Fin e.length->ℕ,(∀c,s c<=d)/\∑c,s c=I.card/\(∏i∈I,V ((F d e).get i))=∏c:Fin e.length,(V (e.get c))^(s c):=by{
induction e with
| nil=>{
refine⟨λc=>fO c,λc=>fO c,?_,?_⟩
{
simp only[f3];have ap:(F d ([]:ae (u K H))).length=0:=rfl
haveI:IsEmpty (Fin (F d ([]:ae (u K H))).length):=⟨λj=>by have P:=j.2;simp[F] at P⟩
have N:I=∅:=Finset.eq_empty_of_isEmpty I;simp[N]}
{
have N:I=∅:=by{ext j;have:j.val<(F d ([]:ae (u K H))).length:=j.2;simp[F] at this}
simp[N]}}
| cons a e ai=>{
let o:=(F d e).length;have ao:(F d (a::e)).length=d+o:=by simp[ef,o]
let z:Fin (d+o) ≃ Fin (F d (a::e)).length:=finCongr ao.symm;let A:an (Fin (d+o)):=I.map z.symm.toEmbedding;let n:an (Fin d):=af.filter λc=>fs o c∈A;let x:an (Fin o):=af.filter λi=>gf d i∈A;obtain⟨T,ab,W,Q⟩:=ai x;let s:Fin (a::e).length->ℕ:=dc n.card T;refine⟨s,λc=>dc (by simpa[s] using mL n) (λi=>ab i) c,?_,?_⟩
{
change ∑c:Fin (e.length+1),s c=I.card;rw[Fin.sum_univ_succ];simp only[s,jf,jg,W];have ak:A.card=n.card+x.card:=by{
rw[<-dh (kV o) (s:=n),<-dh (k0 d) (s:=x),<-lL]
{
congr 1;ext j;refine nR (λc=>by{
simp only[n,x,dD,bX,ad,aB,dl,g5,g8];constructor
{intro D;exact Or.inl ⟨c,D,rfl⟩}
{
rintro (⟨S,M,k⟩|⟨i,_,k⟩)
{exact(m0 _ _ k) ▸ M}
{have:=au Fin.val k;simp at this;omega}}}) (λi=>by{
simp only[n,x,dD,bX,ad,aB,dl,g5,g8];constructor
{intro L;exact Or.inr ⟨i,L,rfl⟩}
{
rintro (⟨c,_,k⟩|⟨am,O,k⟩)
{have:=au Fin.val k;simp at this;omega}
{exact(m7 _ _ k) ▸ O}}}) j}
{rw[iQ];intro j G E;simp only[bX,g5,g8] at G E;obtain⟨c,_,rfl⟩:=G;obtain⟨i,_,J⟩:=E;have:=au Fin.val J;simp at this;omega}}
simpa[A] using ak.symm}
{
have ah:(∏i∈I,V ((F d (a::e)).get i))=(∏c∈n,V ((F d (a::e)).get (z (fs o c))))*(∏i∈x,V ((F d (a::e)).get (z (gf d i)))):=by{
have U:(∏i∈I,V ((F d (a::e)).get i))=∏j∈A,V ((F d (a::e)).get (z j)):=by rw[fI];exact dZ rfl λi _=>by simp[z]
rw[U];have Y:A=n.map (kV o) ∪ x.map (k0 d):=by{
ext j;refine nR (λc=>by{
simp only[n,x,dD,bX,ad,aB,dl,g5,g8];constructor
{intro D;exact Or.inl ⟨c,D,rfl⟩}
{
rintro (⟨S,M,k⟩|⟨i,_,k⟩)
{exact(m0 _ _ k) ▸ M}
{have:=au Fin.val k;simp at this;omega}}}) (λi=>by{
simp only[n,x,dD,bX,ad,aB,dl,g5,g8];constructor
{intro L;exact Or.inr ⟨i,L,rfl⟩}
{
rintro (⟨c,_,k⟩|⟨am,O,k⟩)
{have:=au Fin.val k;simp at this;omega}
{exact(m7 _ _ k) ▸ O}}}) j}
have al:Disjoint (n.map (kV o)) (x.map (k0 d)):=by rw[iQ];intro j G E;simp only[bX,g5,g8] at G E;obtain⟨c,_,rfl⟩:=G;obtain⟨i,_,J⟩:=E;have:=au Fin.val J;simp at this;omega
rw[Y,m4 al,fI,fI];rfl};rw[ah];change _=∏c:Fin (e.length+1),(V ((a::e).get c))^(s c);rw[nm];simp only[s,jf,jg,fk,kb,mI];congr 1
{
have ag:∀c∈n,(F d (a::e)).get (z (fs o c))=a:=λc _=>by{simp only[fk,ef,z,finCongr_apply,nS,nI];rw[mn (by rw[kg];exact c.2)];exact List.getElem_replicate ..}
calc ∏c∈n,V ((F d (a::e)).get (z (fs o c)))
_=∏_∈n,V a:=dZ rfl λc D=>by rw[ag c D]
_=V a^n.card:=m5 _}
{
simp only[fk,Fin.val_succ,mI] at Q ⊢;rw[<-Q];refine dZ rfl λi _=>?_;congr 1;simp only[fk,ef,z,finCongr_apply,nS,nL];rw[mb (by rw[kg];exact ny d i.val)];have Z:∀(j y:ℕ) (P:j<(F d e).length) (hy:y<(F d e).length),j=y->(F d e)[j]'P=(F d e)[y]'hy:=λ_ _ _ _ h=>by subst h;rfl
exact Z _ _ _ _ (by rw[kg];dsimp[finCongr];exact hO d i.val)}}}}
lemma kv {p:ℕ} [cV (cH p)] (bP:5<=p) (aU:∀(r:ℕ) (d:ae (u (g p) r)),(∀e∈d,e≠0)->∀w N,HasCohom (F (p-2) d) w N->2*p*N<=2*w+p*ak d):∀(c:ℕ) (d:ae (u (g p) c)),(∀e∈d,e≠0)->ak d=0->∃s:Fin d.length->ℕ,(∀i,s i<=p-2)/\∑i,s i=c*(p-1)/\coeff (ax.symm λ_:Fin c=>p-1) (∏i:Fin d.length,(V (d.get i))^(s i))≠0:=by{
have bd:∀(c:ℕ) (d:ae (u (g p) c)),(∀e∈d,e≠0)->ak d=0->∃G∈Y (F (p-2) d) (c*p) c,coeff (ax.symm λ_:Fin c=>p-1) (G af)≠0:=by{
intro c;induction c with
| zero=>{
intro d _ _;refine⟨b7 (g p) 0,?_,?_⟩
{
refine⟨λI O=>by simp only[b7];exact al (λE=>by subst E;simp at O),
λI=>by{
by_cases O:I=∅
{subst O;simp only[b7,↓reduceIte,Nat.zero_mul,gN];exact cl ⟨∅,rfl,eV.mpr λaG _=>by rw[Subsingleton.elim aG 0];exact ap _,by simp⟩}
{simp only[b7,O,↓reduceIte];exact ap _}},
λbJ=>by simp at bJ⟩}
{have aH:af=(∅:an (Fin 0)):=Subsingleton.elim _ _;have a8:ax.symm (λ_:Fin 0=>p-1)=0:=Subsingleton.elim _ _;rw[aH,a8];simp[b7]}}
| succ c bs=>{
intro d P aq;let v:u (g p) (c+1):=Z (o c) 1;have aE:v≠0:=λH=>by have:=ao H (o c);simp[v] at this
let J:ae (u (g p) c):=(d.map (S c)).filter (λe=>decide (e≠0));have aN:∀e∈J,e≠0:=λe n=>cf (co.mp n).2;have a4:ak J=0:=iK (by{rw[<-aq];simpa[J] using jk d})
obtain⟨ar,aZ,br⟩:=bs J aN a4;let w:=(c+1)*p;let L:W (g p) (c+1):=
 bE w (λ_=>0) (λe=>if e=p-1 then ar else 0)
have aB:L∈Y (aD (w+1) v++(F (p-2) J).map (A c)) w (c+1):=hW (F (p-2) J) (aX (p-2) aN) (dR (w+1)) (λ_=>0) (λe=>if e=p-1 then ar else 0) (λ_ _=>ap _) (λe _=>by{
split_ifs with n
{subst n;simpa[show w-(p-1)-1=c*p by rw[show w=c*p+p by dsimp[w];ring];omega,show c+1-1=c by omega] using aZ}
{exact ap _}}) (λe _ hwu=>by{
split_ifs with n
{subst n;exfalso;rw[show w=c*p+p by dsimp[w];ring] at hwu;omega}
{rfl}}) (λE=>by omega)
have bu:L∈Y (aD (w+1) v++F (p-2) d) w (c+1):=by{
rw[bL _ (by{
intro e n;rcases di.mp n with x | y
{rw[dg x];exact aE}
{exact aX (p-2) P e y}})]
refine⟨aB.1,aB.2.2,λI _=>⟨aR _ _ (aB.2.1 I),λh aT=>?_⟩⟩
by_cases T:v∈h
{
have a1:z (aD (w+1) v++F (p-2) d) h=z (aD (w+1) v++(F (p-2) J).map (A c)) h:=by{rw[bB,bB];congr 1;rw[bT,bc,bc];congr 1;exact(f2 d h T _ (λ_=>gG)).symm}
have:=bx _ (w-(c+1)) h (aB.2.1 I);rwa[show c+1-U (g p) h=1 by omega,<-a1] at this}
{
have:w+1<=z (aD (w+1) v++F (p-2) d) h:=by{rw[bB,cN,al T];omega}
rw[show w-(c+1)+1-_=0 by omega];exact dv h _}}
have bA:coeff (ax.symm λ_:Fin (c+1)=>p-1) (L af)≠0:=by{
have x:ai (p-1) L=ar:=by rw[show L=bE w (λ_=>0) (λe=>if e=p-1 then ar else 0) from rfl,fC,aw (by rw[show w=c*p+p by dsimp[w];ring];omega),aw rfl]
have y:=au (λf=>coeff (ax.symm λ_:Fin c=>p-1) (f af)) x;have bi:insert (o c) ((af:an (Fin c)).map am)=(af:an (Fin (c+1))):=by ext ay;refine av (by simp) (λi=>by simp) ay
simp only[ai,bi] at y;rw[c7,bD] at y;have a7:(ax.symm λi:Fin (c+1)=>
 if E:i.val<c then (ax.symm λ_:Fin c=>p-1) ⟨i.val,E⟩ else p-1)=(ax.symm λ_:Fin (c+1)=>p-1):=by{ext i;refine av (by simp) (λN=>by simp[N.2]) i}
have aM:(-1:g p)^(af:an (Fin c)).card*coeff (ax.symm λ_:Fin (c+1)=>p-1) (L af)=coeff (ax.symm λ_:Fin c=>p-1) (ar af):=by{
rw[show (ax.symm λ_:Fin (c+1)=>p-1)=(ax.symm λi:Fin (c+1)=>
 if E:i.val<c then (ax.symm λ_:Fin c=>p-1) ⟨i.val,E⟩ else p-1) from a7.symm]
have a0:((af:an (Fin c)).map am).filter (.<o c)=(af:an (Fin c)).map am:=iz (λaG aI=>by obtain⟨aJ,_,rfl⟩:=bX.mp aI;exact gB aJ);have bm:(bv (λ_:Fin c=>p-1) (p-1):Fin (c+1)->ℕ)=λ_=>p-1:=by ext ay;refine av (by simp) (λi=>by simp) ay
simpa[ah,a0,bm] using y}
intro H;rw[H,ag] at aM;exact br aM.symm}
have bt:∀t:ℕ,t<=w+1->∃G∈Y (aD t v++F (p-2) d) w (c+1),coeff (ax.symm λ_:Fin (c+1)=>p-1) (G af)≠0:=by{
intro t bK;induction bf:w+1-t generalizing t with
| zero=>{
have:t=w+1:=by omega
subst this;exact⟨L,bu,bA⟩}
| succ bf bh=>{
obtain⟨G,aA,aK⟩:=bh (t+1) (by omega) (by omega);let j:=aD t v++F (p-2) d;have bC:∀e∈j,e≠0:=λe n=>by{
rcases di.mp n with x | y
{rw[dg x];exact aE}
{exact aX (p-2) P e y}}
have bo:∀(h:aj (g p) (u (g p) (c+1))) (aT:U (g p) h+1=c+1) (T:v ∉ h) (k:u (g p) (c+1)≃ₗ[g p] u (g p) (c+1)),h.map (q k)=D (g p) c->k v=Z (o c) 1->(z j h<=w->¬HasCohom (ab (j.map (q k))) (w-z j h) (c+1))/\(1<=c+1->z j h+1<=w->¬HasCohom (ab (j.map (q k))) (w-z j h-1) c):=by{
intro h aT T k bF a3;let ad:=z d h;have bM:2<=ad:=by have:=(c2 d 0).mp (dP aq) h;omega
have aY:z j h=(p-2)*ad+t:=by{
have bG:z (aD t v) h=t:=by simp[z,mN,T]
rw[show j=aD t v++F (p-2) d from rfl,bB,bG,bc,nV]}
let Q:=ab (d.map (q k));have bq:ab (j.map (q k))=F (p-2) Q:=by{
have aH:ab ((aD t v).map (q k))=[]:=by rw[fn,fz,show (q k) v=Z (o c) 1 from a3,al (by simp[az])]
rw[show j=aD t v++F (p-2) d from rfl,eH,fD,aH,fq,bT,dY]}
have aP:∀e∈Q,e≠0:=λe n H=>by{obtain⟨aG,aI,rfl⟩:=ba.mp n;obtain⟨a9,a2⟩:=co.mp aI;obtain⟨aJ,a5,rfl⟩:=ba.mp a9;exact P aJ a5 (k.injective (by{ext ay;refine av (by simpa[az] using cf a2) (λbl=>by simpa[S] using ao H bl) ay}))}
have aV:ak Q+2<=ad:=by have x:=d1 (d.map (q k));rw[c8 k d,<-bF,bw,aq,aQ] at x;exact x
rw[bq];refine⟨λbH aL=>by{
have:=aU c Q aP _ _ aL;have aF:w=(c+1)*p:=rfl
zify [show 2<=p by omega,bH,show 2<=ad by omega] at aY aV aF this
nlinarith},
λ_ hmw1 aL=>by{
have:=aU c Q aP _ _ aL;have aF:w=(c+1)*p:=rfl;rw[k7] at this
zify [show 2<=p by omega,hmw1,show 2<=ad by omega] at aY aV aF this
nlinarith}⟩}
have bz:M G=0:=funext λI=>by{
by_cases O:I.card=c+2
{have:=mL I;simp at this;omega}
{exact(c0 aA).1 I O}}
have aC:G∈Y (v::j) w (c+1):=by simpa[j,hY] using aA
obtain⟨bn,aC,_,bp,_,bI⟩:=kE j bC v aE w (c+1) bo aC bz;refine⟨bn,aC,?_⟩;rw[bI,cM,coeff_sub,ln bp,cB];exact aK}}
simpa using bt 0 (ch _)}}
intro c d P aq;obtain⟨G,aA,aK⟩:=bd c d P aq;have bk:=aA.2.1 af;have bj:∃I:an (Fin (F (p-2) d).length),I.card=c*(p-1)/\coeff (ax.symm λ_:Fin c=>p-1) (∏N∈I,V ((F (p-2) d).get N))≠0:=by{
by_contra aO;push Not at aO;have H:∀f∈cQ (F (p-2) d) (c*(p-1)),coeff (ax.symm λ_:Fin c=>p-1) f=0:=by intro f be;refine dU ?_ (by simp) (λ_ _ _ _ x y=>by rw[coeff_add,x,y,aW]) (λa _ _ E=>by rw[coeff_smul,E,cb]) be;rintro _ ⟨I,aS,_,rfl⟩;exact aO I aS
exact aK (H _ (by convert bk using 2;rw[mw,ci]))}
obtain⟨I,aS,bN⟩:=bj;obtain⟨s,bg,bO,a6⟩:=lA d I;exact⟨s,bg,by omega,by rwa[<-a6]⟩}
lemma nc:(1:l)^1=1/\(1:l)^2=1/\(1:l)^3=1/\(1:l)^4=1/\(2:l)^1=2/\(2:l)^2=4/\(2:l)^3=3/\(2:l)^4=1/\(3:l)^1=3/\(3:l)^2=4/\(3:l)^3=2/\(3:l)^4=1:=by decide
lemma jc {r:ℕ} (j i h y o x:W l r):let z:=j-y;let n:=i-o;let k:=h-x;let u:=(3:l)•z+(2:l)•n+k;let d:=(4:l)•n+k;let e:=(3:l)•z+(4:l)•n+(3:l)•k
 y+(u+d+e)=j/\
 o+(u+(2:l)•d+(4:l)•e)=i/\
 x+(u+(3:l)•d+(4:l)•e)=h:=by{
dsimp only;have G:∀(a b c:W l r),(3:l)•a+(2:l)•b+c+((4:l)•b+c)+((3:l)•a+(4:l)•b+(3:l)•c)=a/\(3:l)•a+(2:l)•b+c+(2:l)•((4:l)•b+c)+(4:l)•((3:l)•a+(4:l)•b+(3:l)•c)=b/\(3:l)•a+(2:l)•b+c+(3:l)•((4:l)•b+c)+(4:l)•((3:l)•a+(4:l)•b+(3:l)•c)=c:=by{
intro a b c;have H:(3:l)+3=1:=by decide
have M:(2:l)+4+4=0:=by decide
have J:(1:l)+1+3=0:=by decide
have A:(3:l)+4*3=0:=by decide
have E:(2:l)+2*4+4*4=1:=by decide
have F:(1:l)+2*1+4*3=0:=by decide
have D:(2:l)+3*4+4*4=0:=by decide
have L:(1:l)+3*1+4*3=1:=by decide
refine⟨?_,?_,?_⟩
{funext I;simp only[bj,bi,cU,bu];rw[show (3:l)•a I+(2:l)•b I+c I+((4:l)•b I+c I)+((3:l)•a I+(4:l)•b I+(3:l)•c I)=((3:l)+3)•a I+((2:l)+4+4)•b I+((1:l)+1+3)•c I by simp only[dw,bI];abel];rw[H,M,J,bI,dd,dd,aW,aW]}
{funext I;simp only[bj,bi,cU,bu];rw[show (3:l)•a I+(2:l)•b I+c I+((2*4:l)•b I+(2:l)•c I)+((4*3:l)•a I+(4*4:l)•b I+(4*3:l)•c I)=((3:l)+4*3)•a I+((2:l)+2*4+4*4)•b I+((1:l)+2*1+4*3)•c I by simp only[dw,bI,ci];abel];rw[A,E,F,bI,dd,dd,aQ,aW]}
{funext I;simp only[bj,bi,cU,bu];rw[show (3:l)•a I+(2:l)•b I+c I+((3*4:l)•b I+(3:l)•c I)+((4*3:l)•a I+(4*4:l)•b I+(4*3:l)•c I)=((3:l)+4*3)•a I+((2:l)+3*4+4*4)•b I+((1:l)+3*1+4*3)•c I by simp only[dw,bI,ci];abel];rw[A,D,L,bI,dd,dd,aQ,aQ]}}
have⟨e1,e2,e3⟩:=G (j-y) (i-o) (h-x);refine⟨by rw[e1];abel,by rw[e2];abel,by rw[e3];abel⟩}
lemma mj {r:ℕ} (c:Fin r) (d e:W K r):N c (d-e)=N c d-N c e:=by{funext I;simp only[N,cM];split_ifs<;>ring}
lemma jG {r:ℕ} (v:u K r):a3 aP (V v)=V (A r v):=by{simp only[V,bO,bN,aL,eN,rename_X];simp[A]}
lemma mU {r:ℕ} (c v:ac (Fin r) l) (A x P N F i af E z n M k j y h T u L D O o ag H S:ac (Fin r) l):C (1*1)*(C 3*c^2*v^3*A+C 3*c^3*v^2*j)+
 C (3*1)*(c^2*v^3*(-A)+C 2*c^1*v^3*x+C 3*c^2*v^2*y)+
 C (1*3)*(c^3*v^2*(-j)+C 3*c^2*v^2*P+C 2*c^3*v^1*h)+
 C (1*1)*(c^1*v^3*(-x)+C 1*c^0*v^3*N+C 3*c^1*v^2*T)+
 C (3*3)*(c^2*v^2*(-P-y)+C 2*c^1*v^2*F+C 2*c^2*v^1*u)+
 C (1*1)*(c^3*v^1*(-h)+C 3*c^2*v^1*i+C 1*c^3*v^0*L)+
 C (1*1)*(c^0*v^3*(-N)+C 3*c^0*v^2*D)+
 C (1*3)*(c^1*v^2*(-F-T)+C 1*c^0*v^2*E+C 2*c^1*v^1*O)+
 C (3*1)*(c^2*v^1*(-i-u)+C 2*c^1*v^1*z+C 1*c^2*v^0*o)+
 C (1*1)*(c^3*v^0*(-L)+C 3*c^2*v^0*n)+
 C (1*3)*(c^0*v^2*(-E-D)+C 2*c^0*v^1*H)+
 C (1*1)*(c^1*v^1*(-z-O)+C 1*c^0*v^1*M+C 1*c^1*v^0*S)+
 C (3*1)*(c^2*v^0*(-n-o)+C 2*c^1*v^0*k)=
 v*(M+H)+c*(k+S):=by{
have J:(3:l)*2=1:=by decide
have Q:(3:l)*3=4:=by decide
have G:(4:l)*2=3:=by decide
have U:∀(d e:l) (p:ac (Fin r) l),C d*(C e*p)=C (d*e)*p:=λd e p=>by rw[<-bk,<-aL]
have ad:(1:l)*3=3:=by decide
have Y:(3:l)*1=3:=by decide
have ab:(1:l)*1=1:=by decide
simp only[ad,Y,ab,Q,eC,mul_sub,gi,il,sub_mul,bk,U,J,G,ej,pow_one,bV,ci,bK];have V:(C (3:l):ac (Fin r) l)*C 2=1:=by rw[<-aL,J,bV]
have W:(C (4:l):ac (Fin r) l)*C 2=C 3:=by rw[<-aL,G]
have Z:(C (3:l):ac (Fin r) l)*C 3=C 4:=by rw[<-aL,Q]
simp only[<-bk,V,W,Z,bK];ring}
lemma z5_hΔ_id {r:ℕ} (c d:W l r):-(c+(1:l)•d)-(2:l)•-(c+(2:l)•d)+-(c+(3:l)•d)=0:=by{
have e:(-1:l)+2+-1=0:=by decide
have h:(-1:l)+2*2+-3=0:=by decide
funext I;simp only[bj,cM,cz,bi,aM,fg,cU,bu];trans ((-1:l)•c I+(2:l)•c I+(-1:l)•c I)+((-1:l)•d I+(2*2:l)•d I+(-3:l)•d I)
{simp only[neg_smul,bI];abel}
{rw[<-dw,<-dw,<-dw,<-dw,e,h,dd,dd,aW]}}
lemma nA {r:ℕ} (j n c e h k i d:W l r):-j+(2:l)•(-n-h)+(4:l)•(-c-k)+(3:l)•(-e-i)+-d=
 -((j+(2:l)•n+(4:l)•c+(3:l)•e)+(2:l)•(h+(2:l)•k+(4:l)•i+(3:l)•d)):=by{
have x:(2:l)*2=4:=by decide
have o:(2:l)*4=3:=by decide
have u:(2:l)*3=1:=by decide
simp only[cU,gg,fg,bu,x,o,u,bI];abel}
lemma nB {r:ℕ} (j n c e h k i d:W l r):-j+(3:l)•(-n-h)+(4:l)•(-c-k)+(2:l)•(-e-i)+-d=
 -((j+(3:l)•n+(4:l)•c+(2:l)•e)+(3:l)•(h+(3:l)•k+(4:l)•i+(2:l)•d)):=by{
have x:(3:l)*3=4:=by decide
have o:(3:l)*4=2:=by decide
have u:(3:l)*2=1:=by decide
simp only[cU,gg,fg,bu,x,o,u,bI];abel}
lemma nC {r:ℕ} (h j c d e i:W l r):-h+(2:l)•(-j-d)+(4:l)•(-c-e)+(3:l)•-i=
 -((h+(2:l)•j+(4:l)•c)+(2:l)•(d+(2:l)•e+(4:l)•i)):=by{
have n:(2:l)*2=4:=by decide
have k:(2:l)*4=3:=by decide
simp only[cU,gg,fg,bu,n,k];abel}
lemma nD {r:ℕ} (h j c d e i:W l r):-h+(3:l)•(-j-d)+(4:l)•(-c-e)+(2:l)•-i=
 -((h+(3:l)•j+(4:l)•c)+(3:l)•(d+(3:l)•e+(4:l)•i)):=by{
have n:(3:l)*3=4:=by decide
have k:(3:l)*4=2:=by decide
simp only[cU,gg,fg,bu,n,k];abel}
lemma nE {r:ℕ} (e h c d:W l r):-e+(2:l)•(-h-c)+(4:l)•-d=
 -((e+(2:l)•h)+(2:l)•(c+(2:l)•d)):=by{
have i:(2:l)*2=4:=by decide
simp only[cU,gg,fg,bu,i];abel}
lemma nF {r:ℕ} (e h c d:W l r):-e+(3:l)•(-h-c)+(4:l)•-d=
 -((e+(3:l)•h)+(3:l)•(c+(3:l)•d)):=by{
have i:(3:l)*3=4:=by decide
simp only[cU,gg,fg,bu,i];abel}
lemma nG {r:ℕ} (h d c e:W l r):-((h+c)+(d+e))-(-h+(-d-c)+-e)=0:=by abel
lemma mV {r:ℕ} (c d e:W l r) (j:c-(2:l)•d+e=0):((2:l)•c-d)+(3:l)•(d-c)=e:=by{
have i:(3:l)=(2:l)+1:=by decide
have h:(2:l)=1+1:=by decide
have k:e=(2:l)•d-c:=by{
have:e=(c-(2:l)•d+e)+((2:l)•d-c):=by abel
rw[this,j,aQ]}
rw[k,i,h];simp only[dw,gg,bI];abel}
def jq {r:ℕ} (j:ae (u l r)) (k i:ℕ) (p h:u l r) (α:W l r):Prop:=∃e:ℕ->ℕ->W l r,e 0 0=α/\(∀c d,c+d<=4->e c d∈Y (F 3 j) (k+c+d) i)/\(∀c d,1<=c+d->c+d<=4->M (e c d)=-(if 0<c then G p (e (c-1) d) else 0)-(if 0<d then G h (e c (d-1)) else 0))/\(G p (e 2 2)+G h (e 3 1))+(G p (e 1 3)+G h (e 2 2))=0
def aU (c:ℕ):l:=match c with
 | 0=>1
 | 1=>3
 | 2=>1
 | 3=>1
 | _=>0
lemma jr (c:ℕ):aU c*((3-c:ℕ):l)=aU (c+1):=by{
match c with
| 0=>decide
| 1=>decide
| 2=>decide
| 3=>decide
| n+4=>simp[aU]}
lemma dB {r:ℕ} (a:K) (v:u K r) (c:W K r):G (a•v) c=a•G v c:=by{funext I;simp[G,bs,bt,bk]}
lemma cv {r:ℕ} (v:u K r) (c:W K r):G v (-c)=-G v c:=by{funext I;simp[G,N,eE]}
lemma gz {r:ℕ} (v:u K r) (d c:W K r):G v (d-c)=G v d-G v c:=by{rw[dN,cG,cv,<-dN]}
lemma eP {r:ℕ} (v:u K r) (a:K) (c:W K r):G v (a•c)=a•G v c:=by{funext I;simp only[G,N,bi,bs,bt];refine aH rfl λi _=>by split_ifs<;>ring}
end
lemma cm {K:Type*} [bb K] {r w c:ℕ} (e:ae (u K r)) (x:∀j∈e,j≠0) (v:u K r) {i:W K r} (d:i∈Y e w c):G v i∈Y e (w+1) (c+1):=by{
have y:ca (c+1) (G v i):=λI o=>by{
simp only[G,aJ];refine bo λk _=>?_;simp only[N];split_ifs with hk
{have E:=cS hk;have D:=eb.mpr ⟨k,hk⟩;rw[d.1 _ (by omega),ag,ag]}
{simp}}
have z:w+1<c+1->G v i=0:=λF=>by rw[d.2.2 (by omega),bl]
rw[bL e x];refine⟨y,z,λI o=>⟨by{
by_cases n:c<=w
{
simp only[G,aJ];refine IsHomogeneous.sum _ _ _ λk _=>?_;simp only[N];split_ifs with hk
{convert (b5 _ _).mul ((b5 _ _).mul (aR e (w-c) (d.2.1 (I.erase k)))) using 2;omega}
{rw[ag];exact a1 _ _ _}}
{rw[d.2.2 (by omega),bl];exact a1 _ _ _}},
 λh A=>by{
by_cases n:c<=w
{
simp only[G,aJ];refine bq _ λk _=>?_;simp only[N];split_ifs with hk
{exact bh h _ (bh h _ (bd h (by omega) (bx e (w-c) h (d.2.1 (I.erase k)))))}
{rw[ag];exact ap _}}
{rw[d.2.2 (by omega),bl];exact ap _}}⟩⟩}
def js [cV (cH 5)] {r:ℕ} (d:ae (u l r)) (c:aj l (u l r)):Prop:=(c=⊤/\aZ d=⊥)\/(c ⊓ aZ d=⊥/\aG d c+1=2*U l c)
lemma gp [cV (cH 5)] {r:ℕ} {d:ae (u l r)}
 {e:aj l (u l r)} (i:js d e)
 {v:u l r} (o:v∈e) (h:v≠0):
 v ∉ aZ d:=by{
intro c;rcases i with⟨_,j⟩|⟨k,_⟩
{rw[j] at c;exact h c}
{have n:v∈(⊥:aj l (u l r)):=k ▸ (⟨o,c⟩:v∈e ⊓ aZ d);exact h ((eG _).mp n)}}
lemma ml {r:ℕ} (p e:u l r) (d:ℕ->ℕ->W l r):let val:l->W l r:=λlam=>d 4 0+lam•d 3 1+lam^2•d 2 2+lam^3•d 1 3+lam^4•d 0 4;
 (G p (d 2 2)+G e (d 3 1))+(G p (d 1 3)+G e (d 2 2))=(3:l)•G (p+(1:l)•e) (val 1)+(4:l)•G (p+(2:l)•e) (val 2)+(3:l)•G (p+(3:l)•e) (val 3):=by{
intro val;have U:(1:l)^2=1:=by decide
have O:(1:l)^3=1:=by decide
have af:(1:l)^4=1:=by decide
have am:(2:l)^2=4:=by decide
have ad:(2:l)^3=3:=by decide
have Z:(2:l)^4=1:=by decide
have Y:(3:l)^2=4:=by decide
have ai:(3:l)^3=2:=by decide
have S:(3:l)^4=1:=by decide
have ah:(3:l)+4+3=0:=by decide
have N:(3:l)+3+4=0:=by decide
have M:(3:l)+1+2=1:=by decide
have J:(3:l)+2+1=1:=by decide
have z:∀c:ac (Fin r) l,(3:l)•c+(4:l)•c+(3:l)•c=0:=λc=>by rw[<-dw,<-dw,ah,dd]
have A:∀c:ac (Fin r) l,(3:l)•c+(3:l)•c+(4:l)•c=0:=λc=>by rw[<-dw,<-dw,N,dd]
have F:∀c:ac (Fin r) l,(3:l)•c+c+(2:l)•c=c:=λc=>by nth_rw 2 [<-bI l c];rw[<-dw,<-dw,M,bI]
have H:∀c:ac (Fin r) l,(3:l)•c+(2:l)•c+c=c:=λc=>by nth_rw 3 [<-bI l c];rw[<-dw,<-dw,J,bI]
have Q:(4:l)*2=3:=by decide
have P:(3:l)*3=4:=by decide
have V:(4:l)*4=1:=by decide
have T:(3:l)*4=2:=by decide
have ab:(4:l)*3=2:=by decide
have al:(3:l)*2=1:=by decide
have ao:(2:l)*2=4:=by decide
have ak:(2:l)*4=3:=by decide
have L:(2:l)*3=1:=by decide
funext I;simp only[val,U,O,af,am,ad,Z,Y,ai,S,cG,d0,dB,eP,bj,bi,cU,bu,ci,bK,ao,ak,L,Q,P,V,T,ab,al,bI];set y:=G p (d 4 0) I;set E:=G p (d 3 1) I;set k:=G p (d 2 2) I;set h:=G p (d 1 3) I;set x:=G p (d 0 4) I;set n:=G e (d 4 0) I;set i:=G e (d 3 1) I;set j:=G e (d 2 2) I;set o:=G e (d 1 3) I;set D:=G e (d 0 4) I;have ag:k+i+(h+j)=((3:l)•y+(4:l)•y+(3:l)•y)+((3:l)•E+(3:l)•E+(4:l)•E)+((3:l)•k+k+(2:l)•k)+((3:l)•h+(2:l)•h+h)+((3:l)•x+(4:l)•x+(3:l)•x)+((3:l)•n+(3:l)•n+(4:l)•n)+((3:l)•i+i+(2:l)•i)+((3:l)•j+(2:l)•j+j)+((3:l)•o+(4:l)•o+(3:l)•o)+((3:l)•D+(3:l)•D+(4:l)•D):=by rw[z,A,F,H,z,A,F,H,z,A];abel
rw[ag];abel}
lemma lw [cV (cH 5)] {r E n a b:ℕ} (j:ae (u l r)) (aG:∀h∈j,h≠0) (d v:u l (r+1)) (aT:d (o r)=1) (aN:v (o r)=1) (aV:a<=3) (aU:b<=3) (aY:a+b<=5)
 {G:W l r} (x:G∈Y (F 3 j) E n):
 O (V d^a*V v^b) (P G)∈
 Y (F 3 (d::v::j.map (A r))) (E+a+b) n:=by{
let H:=d::v::j.map (A r);have a3:d≠0:=λN=>by have:=ao N (o r);simp[aT] at this
have be:v≠0:=λN=>by have:=ao N (o r);simp[aN] at this
have aO:∀h∈H,h≠0:=λh a8=>by{
rcases c1.mp a8 with rfl | bh
{exact a3}
{
rcases c1.mp bh with rfl | bu
{exact be}
{obtain⟨ay,ax,rfl⟩:=ba.mp bu;exact λN=>aG ay ax (by ext e;simpa[A] using ao N e.castSucc)}}}
rw[bL (F 3 H) (aX 3 aO)];have am:ca n (O (V d^a*V v^b) (P G)):=λI aD=>by simp[O,d7 x.1 I aD]
have ai:E+a+b<n->O (V d^a*V v^b) (P G)=0:=λaF=>by rw[x.2.2 (by omega)];funext I;simp[O,P]
refine⟨am,ai,λI aD=>⟨?_,λc bv=>?_⟩⟩
{
by_cases aF:n<=E
{
simp only[O,P];split_ifs
{rw[ag];exact a1 _ _ _}
{convert (((bZ d).pow a).mul ((bZ v).pow b)).mul (dn (aR _ _ (x.2.1 _))) using 2;omega}}
{rw[x.2.2 (by omega)];simp only[O,P,aM,bH,ite_self,ag];exact a1 _ _ _}}
{
by_cases aF:n<=E
{
simp only[O,P];split_ifs
{rw[ag];exact ap _}
{
by_cases aL:c=D l r
{
have a2:z (F 3 H) (D l r)=6:=by{
rw[bc];simp[H,aI,az,aT,aN];have:∀J:ae (u l r),z (J.map (A r)) (D l r)=0:=λJ=>by{
induction J with
| nil=>simp[bS]
| cons h J Z=>rw[a9,aI,aw (by simp[az,A]),aQ,Z]}
rw[this]}
rw[aL,a2,cy];apply (cn _ _ _).mpr;intro aA aS;have bm:(V d^a*V v^b*MvPolynomial.rename aP (G (af.filter λk:Fin r=>k.castSucc∈I))).IsHomogeneous (E+a+b-n):=by convert (((bZ d).pow a).mul ((bZ v).pow b)).mul (dn (aR _ _ (x.2.1 (af.filter λk:Fin r=>k.castSucc∈I)))) using 2;omega
have bz:aA (o r)<=a+b:=by{
obtain⟨aH,bt,aZ,bn,rfl⟩:=c9.mp (db _ _ aS);have L:=cC (G _) aZ bn;have T:aH (o r)<=a+b:=by have bo:=((bZ d).pow a).mul ((bZ v).pow b);have aJ:=bo (ar.mp bt);rw[bf,bp _ _ (λ_=>by simp)] at aJ;have:=dA (f:=λe=>aH e) (λ_ _=>ch _) (aB (o r));simp at aJ;omega
simp[L];exact T}
have aE:=bm (ar.mp aS);rw[bf,bp _ _ (λ_=>by simp),bO] at aE;have bl:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),aA e=∑e:Fin r,aA e.castSucc:=cE (λe a6=>⟨e.val,(ad.mp a6).2⟩) (λ_ _=>aB _) (λ_ _ _ _ Q=>Fin.ext (by simpa using au Fin.val Q)) (λk _=>⟨k.castSucc,by simp[k.2],by ext;rfl⟩) (λ_ _=>rfl);rw[bl];simp at aE;omega}
{
let i:aj l (u l r):=(c ⊓ D l r).comap (A r);have M:i.map (A r)=c ⊓ D l r:=by{
ext h;simp only[b0,e4,i];exact⟨λ⟨ay,ax,Q⟩=>Q ▸ ax,λ⟨T,L⟩=>by{
have aK:A r (S r h)=h:=by ext m;refine av (by simpa[A] using L.symm) (λe=>by simp[A,S]) m
exact⟨S r h,by rwa[aK],aK⟩}⟩}
have ah:U l i+1=r:=by{
have bi:c ⊔ D l r=⊤:=by{
by_contra bs;have a4:=fT (hg.mpr bs);rw[bF,a5] at a4;have T:c=c ⊔ D l r:=dy eg (by{have bw:U l c<=U l ↥(c ⊔ D l r):=d6 eg;omega})
have L:D l r=c ⊔ D l r:=dy dG (by have a0:U l ↥(D l r)<=U l ↥(c ⊔ D l r):=d6 dG;rw[bR] at a0 ⊢;omega);exact aL (T.trans L.symm)}
have bq:=df c (D l r);rw[bi,bF,a5,bR] at bq;have bk:dp (A (K:=l) r):=λh ay Q=>by ext e;simpa[A] using ao Q e.castSucc
have bA:U l i=U l ↥(c ⊓ D l r):=by rw[<-M];exact(cu bk i).symm
omega}
have aC:z (j.map (A r)) c=z j i:=by{
clear aG aO M ah x;induction j with
| nil=>simp[bS]
| cons h J Z=>{
rw[a9,aI,aI,Z];have:A r h∈c ↔ h∈i:=⟨λy=>⟨y,by simp[az,A]⟩,λy=>y.1⟩;simp[this]}}
have bj:aq c (if d∈c then a else 0) (V d^a):=by{
split_ifs with y
{
clear M ah aC aV aU aY am ai;induction a with
| zero=>simp[dv]
| succ t ab=>rw[dH];exact eh c ab (gD y)}
{exact dv c _}}
have bg:aq c (if v∈c then b else 0) (V v^b):=by{
split_ifs with y
{
clear M ah aC aV aU aY am ai;induction b with
| zero=>simp[dv]
| succ t ab=>rw[dH];exact eh c ab (gD y)}
{exact dv c _}}
have aW:=fj c i (M.symm ▸ fc) (bx (F 3 j) (E-n) i (x.2.1 (af.filter λk:Fin r=>k.castSucc∈I)));rw[show r-U l i=1 by omega,bc] at aW;have a7:=eh c (eh c bj bg) aW;have br:z (F 3 H) c=(if d∈c then 0 else 3)+(if v∈c then 0 else 3)+3*z j i:=by rw[bc];by_cases al:d∈c<;>by_cases ak:v∈c<;>simp[H,aI,aC,al,ak]<;>omega
refine bd c ?_ a7;rw[br];by_cases al:d∈c<;>by_cases ak:v∈c<;>simp[al,ak]<;>omega}}}
{rw[x.2.2 (by omega)];simp only[O,P,aM,bH,ite_self,ag];exact ap _}}}
lemma lG [cV (cH 5)] {r w V:ℕ} (i:ae (u l r)) (aA:∀d∈i,d≠0) (j v:u l (r+1)) (Q:j (o r)=1) (ah:v (o r)=1)
 {ak:W l r} (n:ak∈Y (F 3 ((S r j-S r v)::i)) w V):
 P ak∈Y (F 3 (j::v::i.map (A r))) w V:=by{
let k:=S r j-S r v;let x:=j::v::i.map (A r);have a4:j≠0:=λE=>by have:=ao E (o r);simp[Q] at this
have aO:v≠0:=λE=>by have:=ao E (o r);simp[ah] at this
have am:∀d∈x,d≠0:=λd aP=>by{
rcases c1.mp aP with rfl | aT
{exact a4}
{
rcases c1.mp aT with rfl | aG
{exact aO}
{obtain⟨J,M,rfl⟩:=ba.mp aG;exact λE=>aA J M (by ext e;simpa[A] using ao E e.castSucc)}}}
rw[bL (F 3 x) (aX 3 am)];refine⟨d7 n.1,λaJ=>by rw[n.2.2 aJ];funext I;simp[P],
 λI bh=>⟨?_,λc be=>?_⟩⟩
{
simp only[P];split_ifs
{exact a1 _ _ _}
{exact dn (aR _ _ (n.2.1 _))}}
{
simp only[P];split_ifs
{exact ap _}
{
by_cases aD:c=D l r
{
have aE:z (F 3 x) (D l r)=6:=by{
rw[bc];simp[x,aI,az,Q,ah];have:∀y:ae (u l r),z (y.map (A r)) (D l r)=0:=λy=>by{
induction y with
| nil=>simp[bS]
| cons d y O=>rw[a9,aI,aw (by simp[az,A]),aQ,O]}
rw[this]}
rw[aD,aE,cy];apply (cn _ _ _).mpr;intro T ai;have a2:=dn (aR _ _ (n.2.1 (af.filter λd:Fin r=>d.castSucc∈I)));have aU:=cC _ T ai;have aC:=a2 (ar.mp ai);rw[bf,bp _ _ (λ_=>by simp),bO] at aC;have a0:∑e∈af.filter (λe:Fin (r+1)=>e.val<r),T e=∑e:Fin r,T e.castSucc:=cE (λe aZ=>⟨e.val,(ad.mp aZ).2⟩) (λ_ _=>aB _) (λ_ _ _ _ G=>Fin.ext (by simpa using au Fin.val G)) (λH _=>⟨H.castSucc,by simp[H.2],by ext;rfl⟩) (λ_ _=>rfl);rw[a0];simp[aU] at aC;omega}
{
let h:aj l (u l r):=(c ⊓ D l r).comap (A r);have L:h.map (A r)=c ⊓ D l r:=by{
ext d;simp only[b0,e4,h];exact⟨λ⟨J,M,G⟩=>G ▸ M,λ⟨ax,Z⟩=>by{
have ay:A r (S r d)=d:=by ext m;refine av (by simpa[A] using Z.symm) (λe=>by simp[A,S]) m
exact⟨S r d,by rwa[ay],ay⟩}⟩}
have aK:U l h+1=r:=by{
have a6:c ⊔ D l r=⊤:=by{
by_contra aN;have aH:=fT (hg.mpr aN);rw[bF,a5] at aH;have ax:c=c ⊔ D l r:=dy eg (by{have bi:U l c<=U l ↥(c ⊔ D l r):=d6 eg;omega})
have Z:D l r=c ⊔ D l r:=dy dG (by have a7:U l ↥(D l r)<=U l ↥(c ⊔ D l r):=d6 dG;rw[bR] at a7 ⊢;omega);exact aD (ax.trans Z.symm)}
have aS:=df c (D l r);rw[a6,bF,a5,bR] at aS;have a3:dp (A (K:=l) r):=λd J G=>by ext e;simpa[A] using ao G e.castSucc
have bg:U l h=U l ↥(c ⊓ D l r):=by rw[<-L];exact(cu a3 h).symm
omega}
have aL:z (i.map (A r)) c=z i h:=by{
clear aA am L aK n;induction i with
| nil=>simp[bS]
| cons d y O=>{
rw[a9,aI,aI,O];have:A r d∈c ↔ d∈h:=⟨λN=>⟨N,by simp[az,A]⟩,λN=>N.1⟩;simp[this]}}
have aV:j-v=A r k:=by ext m;refine av (by simp[A,Q,ah]) (λe=>by simp[A,k,S]) m
have bj:z (k::i) h<=z x c:=by{
simp only[x,aI,aL]
by_cases ab:k∈h
{simp only[ab,↓reduceIte,aQ];omega}
{
simp only[ab,↓reduceIte];by_contra ag;push Not at ag;have aF:j∈c:=by by_contra aY;rw[al aY] at ag;omega
have aW:v∈c:=by by_contra a8;rw[al a8] at ag;omega
have aM:A r k∈c:=aV ▸ bQ _ aF aW;exact ab ⟨aM,by simp[az,A]⟩}}
have aq:=fj c h (L.symm ▸ fc) (bx (F 3 (k::i)) (w-V) h (n.2.1 (af.filter λH:Fin r=>H.castSucc∈I)));rw[show r-U l h=1 by omega,bc] at aq;refine bd c ?_ aq;rw[bc];omega}}}}
set_option maxHeartbeats 4800000 in
lemma kP [cV (cH 5)] (jH:ℕ) (eQ:∀(r:ℕ),r<=jH->∀(E:ae (u l r)),(∀T∈E,T≠0)->∀w c9,HasCohom (F 3 E) w c9->2*5*c9<=2*w+5*ak E):∀(b:ℕ) (r:ℕ),r<=jH->∀(x:ae (u l r)),(∀T∈x,T≠0)->c4 x->(∀cy:aj l (u l r),U l cy+1=r->2<=z x cy)->∀(n h:ℕ),2*5*h=2*n+5*ak x->∀(aN:aj l (u l r)),U l aN=b->js x aN->(∀α∈Y (F 3 x) n h,M α=0->∀p∈aN,∀j∈aN,jq x n h p j α)/\(2<=b->∀bv∈aN,∀α∈Y (F 3 x) (n+1) h,M α=0->∃cD∈Y (F 3 x) (n+1) h,M cD=0/\G bv cD=0/\∃db∈Y (F 3 x) (n+1) (h-1),α=cD+M db):=by{
intro b;induction b with
| zero=>{
intro r _ x _ _ _ n h _ aN eL _;have nL:aN=⊥:=lP.mp eL;refine⟨λα dU _ p cT j d3=>?_,λJ=>by omega⟩;rw[nL] at cT d3;subst cT;subst d3
exact⟨λi k=>if i=0/\k=0 then α else 0,by simp,
 λi k _=>by{
dsimp only;split_ifs with J
{rcases J with⟨rfl,rfl⟩;simpa using dU}
{exact ap _}},
 λi k aC _=>by dsimp only;simp only[show¬(i=0/\k=0) by omega,↓reduceIte,a7,fl,aW];split_ifs<;>simp,
 by dsimp only;simp[fl]⟩}
| succ b lO=>{
intro r nq x bn du n5 n h eK aN eL ex
by_cases nx:b=0
{
subst nx
refine⟨λα dU fw p cT j d3=>?_,λJ=>by omega⟩
cases r with
| zero=>{
have kM:p=0:=Subsingleton.elim p 0;have li:j=0:=Subsingleton.elim j 0;subst kM;subst li
exact⟨λi k=>if i=0/\k=0 then α else 0,by simp,
 λi k _=>by{
dsimp only;split_ifs with J
{rcases J with⟨rfl,rfl⟩;simpa using dU}
{exact ap _}},
 λi k aC _=>by dsimp only;simp only[show¬(i=0/\k=0) by omega,↓reduceIte,a7,fl,aW];split_ifs<;>simp,
 by dsimp only;simp[fl,bl,show¬(3=0/\2=0) by omega,show¬(2=0/\3=0) by omega,show¬(1=0/\3=0) by omega,show¬(2=0/\2=0) by omega,show¬(3=0/\1=0) by omega]⟩}
| succ c=>{
have f5:∃aY∈aN,aY≠0:=by by_contra dZ;push Not at dZ;have:aN=⊥:=ft.mpr λe a4=>dZ e a4;rw[this,eA] at eL;omega
obtain⟨aY,fE,fz⟩:=f5;have jz:aN=cp l {aY}:=(dy (eR.mpr (mz.mpr fE)) (by rw[gy fz,eL])).symm;obtain⟨jg,rfl⟩:=hD.mp (jz ▸ cT);obtain⟨jM,rfl⟩:=hD.mp (jz ▸ d3);have hI:=gp ex fE fz;obtain⟨la,_,_,gI,iu,jx,mu⟩:=ie x bn du eK (eQ c (by omega)) aY hI dU fw;have jp:M iu=la-α:=by rw[mu];abel
let L:ℕ->ℕ->W l (c+1):=λi k=>
 if i=0/\k=0 then α
 else if i=1/\k=0 then -G (jg•aY) iu
 else if i=0/\k=1 then -G (jM•aY) iu
 else 0
refine⟨L,by simp[L],λi k _=>?_,λi k aC _=>?_,by simp[L,bl]⟩
{
simp only[L];split_ifs with h00 gP g5
{rcases h00 with⟨rfl,rfl⟩;simpa using dU}
{
rcases gP with⟨rfl,rfl⟩
have gb:1<=h:=by{
by_contra cN;have:h=0:=by omega
subst this;have:ak x=0:=by omega
have eZ:a0 x ⊤:=by have aC:=dL bn du;have cd:=du ⊤;simp[a0,aG,this,bF,a5] at aC cd ⊢;omega
exact hI (dE eZ trivial)}
exact bP _ (by have gQ:=cm _ (aX 3 bn) (jg•aY) jx;rwa[show h-1+1=h by omega] at gQ)}
{
rcases g5 with⟨rfl,rfl⟩
have gb:1<=h:=by{
by_contra cN;have:h=0:=by omega
subst this;have:ak x=0:=by omega
have eZ:a0 x ⊤:=by have aC:=dL bn du;have cd:=du ⊤;simp[a0,aG,this,bF,a5] at aC cd ⊢;omega
exact hI (dE eZ trivial)}
exact bP _ (by have gQ:=cm _ (aX 3 bn) (jM•aY) jx;rwa[show h-1+1=h by omega] at gQ)}
{exact ap _}}
{
by_cases gP:i=1/\k=0
{
rcases gP with⟨rfl,rfl⟩
simp[L,cc,bU,cF,jp,dN,cG,cv,dB,gI]}
{
by_cases g5:i=0/\k=1
{
rcases g5 with⟨rfl,rfl⟩
simp[L,cc,bU,cF,jp,dN,cG,cv,dB,gI]}
{
by_cases m8:i=2/\k=0
{
rcases m8 with⟨rfl,rfl⟩
simp[L,a7,cv,dB,eP,da,bl]}
{
by_cases mW:i=0/\k=2
{
rcases mW with⟨rfl,rfl⟩
simp[L,a7,cv,dB,eP,da,bl]}
{
by_cases lk:i=1/\k=1
{
rcases lk with⟨rfl,rfl⟩
simp[L,a7,cv,dB,eP,da,bl]}
{
have mG:¬(i-1=0/\k=0):=by omega
have kH:¬(i-1=1/\k=0):=by omega
have m9:¬(i-1=0/\k=1):=by omega
have kv:¬(i=0/\k-1=0):=by omega
have om:¬(i=1/\k-1=0):=by omega
have l6:¬(i=0/\k-1=1):=by omega
have lV:¬(i=0/\k=0):=by omega
simp only[L,lV,gP,g5,mG,kH,m9,kv,om,l6,↓reduceIte,a7,bl,bA,aW];split_ifs<;>simp[bl]}}}}}}}}
have oV:2<=b+1:=by omega
cases r with
| zero=>{
have:=dz aN;rw[a5] at this;omega}
| succ c=>{
have gb:1<=h:=by{
by_contra cN;have:h=0:=by omega
subst this;have gf:ak x=0:=by omega
have eZ:a0 x ⊤:=by have aC:=dL bn du;have cd:=du ⊤;simp[a0,aG,gf,bF,a5] at aC cd ⊢;omega
have f5:∃aY∈aN,aY≠0:=by by_contra dZ;push Not at dZ;have:aN=⊥:=ft.mpr λe a4=>dZ e a4;rw[this,eA] at eL;omega
obtain⟨aY,fE,fz⟩:=f5;exact gp ex fE fz (dE eZ trivial)}
have jl:∀bv∈aN,∀α∈Y (F 3 x) (n+1) h,M α=0->∃cD∈Y (F 3 x) (n+1) h,M cD=0/\G bv cD=0/\∃db∈Y (F 3 x) (n+1) (h-1),α=cD+M db:=by{
intro bv fL α dU fw
by_cases hz:bv=0
{subst hz;exact⟨α,dU,fw,fl α,0,ap _,by simp[a7]⟩}
obtain⟨im,n2,ov,ka,k3⟩:=ns x bn du eK gb (eQ c (by omega)) n5 dU fw
have kU:∀t∈im,∃cD∈Y (F 3 x) (n+1) h,M cD=0/\G bv cD=0/\∃db∈Y (F 3 x) (n+1) (h-1),M (Q (q t.2.1.symm) (O (aK ((F 3 x).map (q t.2.1)) (D l c)) (P t.2.2)))=cD+M db:=by{
intro⟨K,aD,cO⟩ f6;obtain⟨nW,hk,jd,iC,mH,iV,jB,mI⟩:=n2 (K,aD,cO) f6;let a8:=x.map (q aD);let dh:=ab a8
have j6:∀e∈a8,e≠0:=λe a4 bM=>by obtain⟨bg,cP,rfl⟩:=ba.mp a4;exact bn bg cP (aD.injective (by simpa using bM))
have hB:∀e∈dh,e≠0:=λe a4 bM=>by obtain⟨bg,cP,rfl⟩:=ba.mp a4;obtain⟨hJ,hp⟩:=co.mp cP;exact j6 bg hJ (by ext d;refine av (by simpa[az] using cf hp) (λai=>by simpa[S] using ao bM ai) d)
have oj:c4 a8:=λy=>by{
have:=du (y.map (q aD.symm));have aC:=er aD x (y.map (q aD.symm));have iE:(y.map (q aD.symm)).map (q aD)=y:=by ext e;simp[b0]
rw[iE] at aC;rw[aC];have fP:U l ↥(y.map (q aD.symm))=U l ↥y:=cW aD.symm y;rwa[fP] at this}
have gs:c4 dh:=hN oj;have kq:2*5*(h-1)=2*(n-5)+5*ak dh:=by rw[mH];omega
have nH:(F 3 x).map (q aD)=F 3 a8:=bT 3 (q aD) x
have gY:z (F 3 a8) (D l c)=6:=by rw[bc,<-hk,bw,jd]
by_cases jo:bv∈K
{
let dJ:u l c:=S c (aD bv);have ok:aD bv∈D l c:=by rw[<-hk];exact⟨bv,jo,rfl⟩
have iw:A c dJ=aD bv:=by ext d;refine av (by simpa[A,az] using ok.symm) (λai=>by simp[A,dJ,S]) d
have oB:dJ≠0:=λbM=>hz (aD.injective (by rw[<-iw,bM,bH,bH]))
have iS:dJ ∉ aZ dh:=by{
intro kh;have eC:=gj (fA hB gs)
have fR:a0 x (((aZ dh).map (A c)).map (q aD.symm)):=by{
simp only[a0] at eC ⊢;have aC:=er aD.symm a8 ((aZ dh).map (A c));have fm:a8.map (q aD.symm)=x:=by simp[a8,b1,cK,aD.symm_apply_apply]
rw[fm] at aC;rw[aC,cW];exact eC}
have fD:=dE fR;exact gp ex fL hz (fD ⟨A c dJ,⟨dJ,kh,rfl⟩,by rw[iw];simp⟩)}
cases c with
| zero=>{
have:=dz aN;rw[a5] at this;omega}
| succ be=>{
obtain⟨dC,l7,jr,n6,di,lC,m4⟩:=ie dh hB gs kq (eQ be (by omega)) dJ iS iV jB;have j0:∀e∈F 3 a8,e≠0:=aX 3 j6;have ju:ab (F 3 a8)=F 3 dh:=dY 3 a8;let dP:=M (O (aK (F 3 a8) (D l (be+1))) (P dC))
have mJ:dP∈Y (F 3 a8) (n+1) h:=by{
have l4:z (F 3 a8) (D l (be+1))<=n+1:=by rw[gY];omega
have J:=is gb (F 3 a8) j0 l4 dC (by rw[gY,ju];simpa[show n+1-6=n-5 by omega] using l7) jr;convert J using 2}
have nr:G (aD bv) dP=0:=by{
have dT:dP=∑d:Fin (be+2),N d (O (aA d (aK (F 3 a8) (D l (be+1)))) (P dC)):=by{
simp only[dP,fJ,e8,jr,show P (0:W l (be+1))=0 by funext I;simp[P],
 show O (aK (F 3 a8) (D l (be+1))) (0:W l (be+2))=0 by funext I;simp[O],aW]}
have kQ:∀(f3:Fin (be+2)->W l (be+2)),G (aD bv) (∑d,f3 d)=∑d,G (aD bv) (f3 d):=λf3=>by{
funext I;simp only[G,aJ,N];have lj:∀c9:Fin (be+2),C (aD bv c9)*(if c9∈I then C (ah l c9 (I.erase c9))*(∑d,f3 d (I.erase c9)) else 0)=∑d,C (aD bv c9)*(if c9∈I then C (ah l c9 (I.erase c9))*f3 d (I.erase c9) else 0):=λc9=>by by_cases kb:c9∈I<;>simp[kb,bt]
simp_rw [lj];rw[dM]}
rw[dT,kQ];refine bo λd _=>?_
rw[ev,e5,hT,show G (aD bv) (P dC)=P (G dJ dC) by{
rw[<-iw];funext I
have lm:G (A (be+1) dJ) (P dC) I=∑ai:Fin (be+1),C (dJ ai)*N ai.castSucc (P dC) I:=by simp only[G,aJ];rw[bO];simp only[show A (be+1) dJ (o (be+1))=0 by simp[A],bH,cq,aW];exact aH rfl λai _=>by simp[A]
rw[lm];simp only[P]
by_cases bp:o (be+1)∈I
{
rw[aw bp];refine bo λai _=>?_
simp only[N];by_cases bK:ai.castSucc∈I
{rw[aw bK,P,aw (a2.mpr ⟨(aO ai).symm,bp⟩),ag,ag]}
{rw[al bK,ag]}}
{
rw[al bp];simp only[G,aJ,bN]
let eE:an (Fin (be+1)):=af.filter λai=>ai.castSucc∈I;refine aH rfl λai _=>?_;rw[aL,eN];congr 1;simp only[N]
by_cases gC:ai.castSucc∈I
{
have hU:ai∈eE:=by simp[eE,gC]
have ip:o (be+1) ∉ I.erase ai.castSucc:=λJ=>bp (dV J)
have fC:af.filter (λm:Fin (be+1)=>m.castSucc∈I.erase ai.castSucc)=eE.erase ai:=by ext m;simp[eE,a2,b9]
have mK:((I.erase ai.castSucc).filter (.<ai.castSucc)).card=((eE.erase ai).filter (.<ai)).card:=by{
refine hh (λm ax=>⟨m.val,jy (ad.mp ax).2 ai.2⟩) ?_ ?_ ?_
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩
refine ad.mpr ⟨a2.mpr ⟨λbf=>(a2.mp cI).1 (Fin.ext (by simpa using au Fin.val bf)),by simp[eE,hm];exact dV cI⟩,cQ⟩}
{intro ja _ j4 _ bf;exact Fin.ext (by simpa using au Fin.val bf)}
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩;rcases a2.mp cI with⟨fa,e2⟩
exact⟨m.castSucc,ad.mpr ⟨a2.mpr ⟨λbf=>fa (b9.mp bf),(ad.mp e2).2⟩,cQ⟩,rfl⟩}}
rw[aw gC,aw hU,aL,eN,P,al ip,fC];congr 2;simp only[ah,mK];rfl}
{
have hU:ai ∉ eE:=by simp[eE,gC]
rw[al gC,al hU,bH]}}},
n6,show P (0:W l (be+1))=0 by funext I;simp[P],
show O _ (0:W l (be+2))=0 by funext I;simp[O],
bl,bA]}
let cX:W l (be+2):=
 ∑d:Fin (be+2),N d (O (aA d (aK (F 3 a8) (D l (be+1)))) (P di))
have lv:cX∈Y (F 3 a8) (n+1) (h-1):=by{
have fF:di∈Y (ab (F 3 a8)) (n-5) (h-2):=by rw[ju];convert lC using 2;omega
have md:2<=h:=by{
by_contra dj;have oC:h=1:=by omega
have gf:ak dh=0:=by omega
have nt:a0 dh ⊤:=by have aC:=dL hB gs;have cd:=gs ⊤;simp[a0,aG,gf,bF,a5] at aC cd ⊢;omega
exact iS (dE nt trivial)}
have mP:ca (h-1) (∑d:Fin (be+2),N d (O (aA d (aK (F 3 a8) (D l (be+1)))) (P di))):=λI h0=>by{
simp only[aJ];refine bo λd _=>?_;simp only[N];split_ifs with bK
{rw[O,d7 fF.1 _ (by have:=cS bK;have:=eb.mpr ⟨d,bK⟩;omega),ag,ag]}
{rfl}}
rw[bL _ j0]
refine⟨mP,λgQ=>by dsimp[cX];rw[fF.2.2 (by omega)];funext I;simp[P,O,N],λI oI=>⟨by{
dsimp[cX];simp only[aJ];refine IsHomogeneous.sum _ _ _ λd _=>by{
simp only[N];split_ifs with bK
{
simp only[O,P];split_ifs
{rw[ag,ag];exact a1 _ _ _}
{
have nV:(aA d (aK (F 3 a8) (D l (be+1)))).IsHomogeneous 5:=by{have:=gu d (gr (F 3 a8) (D l (be+1)));rwa[gY] at this}
by_cases lF:h-2<=n-5
{convert (b5 _ _).mul (nV.mul (dn (aR _ _ (fF.2.1 _)))) using 2;omega}
{rw[fF.2.2 (by omega)];simp[a1]}}}
{exact a1 _ _ _}}},
λy eD=>by{
by_cases oQ:h-2<=n-5
{
have cN:=ix (F 3 a8) (n-5) (h-2) di fF y I
rw[gY] at cN;have oS:U l y+1=be+2:=eD;have oW:5<=n:=iC;have oP:2<=h:=md;have ot:be+2-U l y=1:=by omega
rw[ot] at cN;exact bd y (by omega) cN}
{
have of:di=0:=fF.2.2 (by omega)
dsimp[cX];simp only[of,show P (0:W l (be+1))=0 by funext K;simp[P],
 show∀p,O p (0:W l (be+2))=0 from λp=>by funext K;simp[O],
 f7,g2,aM]
exact ap _}}⟩⟩}
have lc:M (O (aK (F 3 a8) (D l (be+1))) (P cO))=dP+M cX:=by{
have lo:M (O (aK (F 3 a8) (D l (be+1))) (P (M di)))=-M cX:=by have J:=fJ (aK (F 3 a8) (D l (be+1))) (P di);rw[e8] at J;have ga:=au M J;rw[d4,b2] at ga;have:M (O (aK (F 3 a8) (D l (be+1))) (P (M di)))=-M (∑d,N d (O (aA d (aK (F 3 a8) (D l (be+1)))) (P di))):=gZ ga.symm;simpa[cX] using this
have km:cO=dC-M di:=by rw[m4];abel
rw[km,show P (dC-M di)=P dC-P (M di) by funext I;simp[P];split_ifs<;>simp,
 show O (aK (F 3 a8) (D l (be+1))) (P dC-P (M di))=O (aK (F 3 a8) (D l (be+1))) (P dC)-O (aK (F 3 a8) (D l (be+1))) (P (M di)) by funext I;simp[O,mul_sub],
 cA,lo]
simp only[dP,cX,dN,neg_one_smul];abel}
refine⟨Q (q aD.symm) dP,by have ax:=bW (q aD.symm) aD.symm.surjective _ (n+1) h mJ;rw[bT,show a8.map (q aD.symm)=x by simp[a8,b1,cK,aD.symm_apply_apply]] at ax;exact ax,
by rw[cj];simp[dP,d4,cL],
by rw[<-fx aD bv,show Q (q aD) (Q (q aD.symm) dP)=dP from cY aD.symm dP];exact nr,
Q (q aD.symm) cX,
by have ax:=bW (q aD.symm) aD.symm.surjective _ (n+1) (h-1) lv;rw[bT,show a8.map (q aD.symm)=x by simp[a8,b1,cK,aD.symm_apply_apply]] at ax;exact ax,
by rw[nH,cj,lc,fM,cj]⟩}}
{
obtain⟨H,iy,d2⟩:=e0 K nW bv jo;let aT:=x.map (q H);let ar:=ab aT;let ce:aj l (u l c):=(aN.map (q H) ⊓ D l c).comap (A c)
have g4:∀e∈aT,e≠0:=λe a4 bM=>by obtain⟨bg,cP,rfl⟩:=ba.mp a4;exact bn bg cP (H.injective (by simpa using bM))
have dc:∀e∈ar,e≠0:=λe a4 bM=>by obtain⟨bg,cP,rfl⟩:=ba.mp a4;obtain⟨hJ,hp⟩:=co.mp cP;exact g4 bg hJ (by ext d;refine av (by simpa[az] using cf hp) (λai=>by simpa[S] using ao bM ai) d)
have h3:c4 aT:=λy=>by{
have:=du (y.map (q H.symm));have aC:=er H x (y.map (q H.symm));have iE:(y.map (q H.symm)).map (q H)=y:=by ext e;simp[b0]
rw[iE] at aC;rw[aC];have fP:U l ↥(y.map (q H.symm))=U l ↥y:=cW H.symm y;rwa[fP] at this}
have eH:c4 ar:=hN h3;have f2:z aT (D l c)=2:=by rw[<-iy,bw,jd]
have k4:ak ar=ak x:=by have aC:=d1 aT;rw[c8 H x,f2] at aC;have cd:=dL g4 h3;have oU:=dL dc eH;have ii:=dW aT (D l c);rw[f2,show aG aT (D l c)=ar.length by simp[ar,ab,aG]] at ii;rw[c8 H x] at cd;omega
have od:ce.map (A c)=aN.map (q H) ⊓ D l c:=by{
ext e;simp only[b0,e4,ce]
exact⟨λ⟨bg,cP,bf⟩=>bf ▸ cP,λ⟨aC,cd⟩=>by{
have eK:A c (S c e)=e:=by ext m;refine av (by simpa[A,az] using cd.symm) (λai=>by simp[A,S]) m
exact⟨S c e,by rwa[eK],eK⟩}⟩}
have iK:U l ce=b:=by{
have mi:aN.map (q H) ⊔ D l c=⊤:=by{
have oq:D l c<aN.map (q H) ⊔ D l c:=f9 dG λeK=>by have:H bv∈D l c:=eK.symm ▸ gv ⟨bv,fL,rfl⟩;rw[d2] at this;simp[az] at this
have kV:=fT oq;rw[bR] at kV;exact jI (by have:=dz (aN.map (q H) ⊔ D l c);rw[a5] at this ⊢;omega)}
have oh:=df (aN.map (q H)) (D l c);rw[mi,bF,a5,bR,cu H.injective,eL] at oh;have me:dp (A (K:=l) c):=λe bg bf=>by ext ai;simpa[A] using ao bf ai.castSucc
rw[<-cu me ce,od];omega}
have kT:∃bz aY T v:u l (c+1),∃ch cr:l,ch≠0/\cr≠0/\bz=ch•T/\aY=cr•v/\T (o c)=1/\v (o c)=1/\aT.Perm (bz::aY::ar.map (A c)):=by{
let fo:=aT.filter λe=>decide (e ∉ D l c);let gm:=aT.filter λe=>decide (e∈D l c);have iB:fo.length=2:=by simpa[fo,z] using f2
obtain⟨bz,aY,houts_eq⟩:∃bz aY,fo=[bz,aY]:=by{
match J:fo with
| [bz,aY]=>exact⟨bz,aY,rfl⟩
| []=>simp[J] at iB
| [_]=>simp[J] at iB
| _::_::_::_=>simp[J] at iB}
have mM:bz∈fo:=by rw[houts_eq];simp
have mS:aY∈fo:=by rw[houts_eq];simp
have mO:bz ∉ D l c:=cf (co.mp mM).2;have lr:aY ∉ D l c:=cf (co.mp mS).2;let ch:l:=bz (o c);let cr:l:=aY (o c);have eg:ch≠0:=by simpa[ch,az] using mO
have ed:cr≠0:=by simpa[cr,az] using lr
let T:u l (c+1):=ch⁻¹•bz;let v:u l (c+1):=cr⁻¹•aY;have dA:T (o c)=1:=by simp[T,ch,b4 eg]
have d6:v (o c)=1:=by simp[v,cr,b4 ed]
have ey:bz=ch•T:=by simp[T,bu,es eg]
have eB:aY=cr•v:=by simp[v,bu,es ed]
have nz:ar.map (A c)=gm:=by{
simp only[ar,ab,gm,b1]
have:∀ai:ae (u l (c+1)),(ai.filter λe=>decide (e∈D l c)).map (A c ∘ S c)=ai.filter λe=>decide (e∈D l c):=λai=>by{
induction ai with
| nil=>simp
| cons e fd dR=>{
simp only[br];split_ifs with a4
{
simp only[a9,dR,mx]
congr 1;ext m;refine av ?_ (λgB=>by simp[A,S]) m;simpa[A,az] using (cf a4).symm}
{exact dR}}}
exact this aT}
have lq:aT.Perm (fo++gm):=by{
have m1:∀(ai:ae (u l (c+1))) (j:u l (c+1)->Bool),ai.Perm (ai.filter j++ai.filter (λe=>!j e)):=λai j=>by{
induction ai with
| nil=>simp
| cons a t d9=>{
simp only[br];cases j a
{
simp only[cx,↓reduceIte,nK]
exact(d9.cons a).trans (nv.symm)}
{
simp only[↓reduceIte,nO,cx,kJ]
exact d9.cons a}}}
have jD:=m1 aT (λe=>decide (e ∉ D l c))
have lR:(aT.filter λe=>!decide (e ∉ D l c))=gm:=by congr 1;funext e;simp
rw[lR] at jD;exact jD}
have fi:aT.Perm (bz::aY::ar.map (A c)):=by rw[nz];simpa[houts_eq] using lq
exact⟨bz,aY,T,v,ch,cr,eg,ed,ey,eB,dA,d6,fi⟩}
obtain⟨bz,aY,T,v,ch,cr,eg,ed,ey,eB,dA,d6,fi⟩:=kT
have e9:js ar ce/\S c T∈ce/\S c v∈ce:=by{
rcases ex with⟨il,hW⟩|⟨ko,oo⟩
{
have ik:ce=⊤:=eV.mpr λbg _=>by{change A c bg∈aN.map (q H) ⊓ D l c;exact⟨by rw[il];exact⟨H.symm (A c bg),trivial,by simp⟩,by simp[az,A]⟩}
have on:aZ ar=⊥:=ft.mpr λbg cP=>by{
have eC:=gj (fA dc eH)
have fR:a0 x (((aZ ar).map (A c)).map (q H.symm)):=by{
simp only[a0] at eC ⊢;have aC:=er H.symm aT ((aZ ar).map (A c));have fm:aT.map (q H.symm)=x:=by simp[aT,b1,cK,H.symm_apply_apply]
rw[fm] at aC;rw[aC,cW];exact eC}
have fD:=dE fR;rw[hW] at fD;have:=fD ⟨A c bg,⟨bg,cP,rfl⟩,rfl⟩;exact(by have:A c bg=0:=H.symm.injective (by simpa using this);ext ai;simpa[A] using ao this ai.castSucc)}
exact⟨Or.inl ⟨ik,on⟩,ik ▸ trivial,ik ▸ trivial⟩}
{
have g1:ce ⊓ aZ ar=⊥:=ft.mpr λbg ⟨hyZ,hyT⟩=>by{
have eC:=gj (fA dc eH)
have fR:a0 x (((aZ ar).map (A c)).map (q H.symm)):=by{
simp only[a0] at eC ⊢;have aC:=er H.symm aT ((aZ ar).map (A c));have fm:aT.map (q H.symm)=x:=by simp[aT,b1,cK,H.symm_apply_apply]
rw[fm] at aC;rw[aC,cW];exact eC}
have fD:=dE fR
have cI:H.symm (A c bg)∈aN:=by obtain⟨iL,bM,bf⟩:=hyZ.1;simpa[<-bf] using bM
have cQ:H.symm (A c bg)∈aZ x:=fD ⟨A c bg,⟨bg,hyT,rfl⟩,rfl⟩;have fH:H.symm (A c bg)∈(⊥:aj l (u l (c+1))):=ko ▸ (⟨cI,cQ⟩:H.symm (A c bg)∈aN ⊓ aZ x);have cN:A c bg=0:=H.symm.injective (by simpa using (eG _).mp fH);ext ai;simpa[A] using ao cN ai.castSucc}
have ki:aG ar ce<=2*b-1:=by{
have:=eH ce;have mC:¬a0 ar ce:=λf6=>by{
have nh:=dE f6
have ny:∃bg∈ce,bg≠0:=by by_contra dZ;push Not at dZ;have:ce=⊥:=ft.mpr λbg cP=>dZ bg cP;rw[this,eA] at iK;omega
obtain⟨bg,cP,mL⟩:=ny;have fH:bg∈(⊥:aj l (u l c)):=g1 ▸ (⟨cP,nh cP⟩:bg∈ce ⊓ aZ ar);exact mL ((eG _).mp fH)}
simp only[a0] at mC;omega}
have mf:aG aT (aN.map (q H))=2*b+1:=by have lY:=er H x aN;rw[eL] at oo;rw[lY];omega
have nI:bz∈aN.map (q H) ↔ T∈aN.map (q H):=⟨λJ=>by simpa[ey,bu,b4 eg] using ay _ ch⁻¹ J,
 λJ=>ey ▸ ay _ ch J⟩
have mT:aY∈aN.map (q H) ↔ v∈aN.map (q H):=⟨λJ=>by simpa[eB,bu,b4 ed] using ay _ cr⁻¹ J,
 λJ=>eB ▸ ay _ cr J⟩
have ht:aG aT (aN.map (q H))=(if T∈aN.map (q H) then 1 else 0)+(if v∈aN.map (q H) then 1 else 0)+aG ar ce:=by{
have hO:((ar.map (A c)).filter (λe=>decide (e∈aN.map (q H)))).length=aG ar ce:=by{
clear mf ki fi;induction ar with
| nil=>simp[aG]
| cons e fd dR=>{
simp only[a9,br,aG];have jm:A c e∈aN.map (q H) ↔ e∈ce:=⟨λJ=>⟨J,by simp[az,A]⟩,λJ=>J.1⟩
by_cases a4:e∈ce
{simp only[a4,jm.mpr a4,dO,↓reduceIte,ct];exact au (.+1) dR}
{
have hs:A c e ∉ aN.map (q H):=mt jm.mp a4
simp only[a4,hs,c3,cx,↓reduceIte];exact dR}}}
have cT:=(fi.filter (λe=>decide (e∈aN.map (q H)))).length_eq;simp only[aG] at cT ⊢;rw[cT];simp only[br,nI,mT];have fZ:(nT (λe=>decide (e∈aN.map (q H))) (ar.map (A c))).length=aG ar ce:=hO;simp only[aG] at fZ ⊢
by_cases fs:T∈aN.map (q H)<;>by_cases d8:v∈aN.map (q H)
{simp only[fs,d8,dO,↓reduceIte,ct,fZ];omega}
{simp only[fs,d8,dO,c3,cx,↓reduceIte,ct,fZ];omega}
{simp only[fs,d8,dO,c3,cx,↓reduceIte,ct,fZ];omega}
{simp only[fs,d8,c3,cx,↓reduceIte,fZ];omega}}
have jX:T∈aN.map (q H):=by by_contra J;split_ifs at ht<;>omega
have jf:v∈aN.map (q H):=by by_contra J;split_ifs at ht<;>omega
have oz:aG ar ce+1=2*b:=by rw[aw jX,aw jf] at ht;omega
have mX:S c T∈ce:=by{
change A c (S c T)∈aN.map (q H) ⊓ D l c
have dT:A c (S c T)=T-H bv:=by ext m;refine av (by simp[A,d2,dA]) (λai=>by simp[A,d2,S,aO]) m
rw[dT];exact⟨bQ _ jX ⟨bv,fL,rfl⟩,by simp[az,d2,dA]⟩}
have nm:S c v∈ce:=by{
change A c (S c v)∈aN.map (q H) ⊓ D l c
have dT:A c (S c v)=v-H bv:=by ext m;refine av (by simp[A,d2,d6]) (λai=>by simp[A,d2,S,aO]) m
rw[dT];exact⟨bQ _ jf ⟨bv,fL,rfl⟩,by simp[az,d2,d6]⟩}
exact⟨Or.inr ⟨g1,by rwa[iK]⟩,mX,nm⟩}}
have kt:S c T≠S c v:=λdT=>by{
have nZ:T=v:=by ext m;refine av (by rw[dA,d6]) (λgB=>ao dT gB) m
let dv:aj l (u l (c+1)):=cp l {T};have lb:bz∈dv:=ey ▸ ay dv ch (cl (hc T));have ox:aY∈dv:=by rw[eB,<-nZ];exact ay dv cr (cl (hc T))
have oJ:2<=aG aT dv:=by have cT:=(fi.filter (λe=>decide (e∈dv))).length_eq;simp only[aG] at cT ⊢;rw[cT];simp[br,lb,ox]
have jT:T≠0:=λbM=>by have:=ao bM (o c);simp[dA] at this
have j5:U l dv=1:=gy jT;have i0:a0 aT dv:=by have:=h3 dv;rw[j5] at this;unfold a0;rw[j5];omega
have l9:a0 x (dv.map (q H.symm)):=by{
simp only[a0] at i0 ⊢;have aC:=er H.symm aT dv;have fm:aT.map (q H.symm)=x:=by simp[aT,b1,cK,H.symm_apply_apply]
rw[fm] at aC;rw[aC,cW];exact i0}
have lK:H.symm T∈aZ x:=dE l9 ⟨T,cl (hc T),rfl⟩
have lJ:H.symm T∈aN:=by{
have kE:H bv∈aN.map (q H):=⟨bv,fL,rfl⟩
have ke:T∈aN.map (q H):=by{
rcases ex with⟨il,_⟩| _
{rw[il];exact⟨H.symm T,trivial,by simp⟩}
{
have:=aE (aN.map (q H)) (show A c (S c T)∈aN.map (q H) from e9.2.1.1) kE
have lA:A c (S c T)+H bv=T:=by ext m;refine av (by simp[A,d2,dA]) (λgB=>by simp[A,d2,S,aO]) m
rwa[lA] at this}}
obtain⟨iL,bM,bf⟩:=ke;simpa[<-bf] using bM}
exact gp ex lJ (λbM=>jT (H.symm.injective (by simpa using bM))) lK}
let a6:u l (c+1)≃ₗ[l] u l (c+1):=aD.symm.trans H
have gX:∀w:u l c,a6 (A c w)∈D l c:=λw=>by{
have aC:aD.symm (A c w)∈K:=by{
have cN:A c w∈K.map (q aD):=by rw[hk];simp[az,A]
obtain⟨iL,bM,bf⟩:=cN;simpa[<-bf] using bM}
change H (aD.symm (A c w))∈D l c;rw[<-iy];exact⟨aD.symm (A c w),aC,rfl⟩}
have iI:∀w:u l c,a6.symm (A c w)∈D l c:=λw=>by{
have aC:H.symm (A c w)∈K:=by{
have cN:A c w∈K.map (q H):=by rw[iy];simp[az,A]
obtain⟨iL,bM,bf⟩:=cN;simpa[<-bf] using bM}
change aD (H.symm (A c w))∈D l c;rw[<-hk];exact⟨H.symm (A c w),aC,rfl⟩}
let bq:u l c≃ₗ[l] u l c:={
 toFun:=λw=>S c (a6 (A c w))
 invFun:=λw=>S c (a6.symm (A c w))
 map_add':=λe bg=>by ext ai;simp[A,S,bY]
 map_smul':=λi e=>by ext ai;simp[A,S,c5]
 left_inv:=λw=>by{
have iM:A c (S c (a6 (A c w)))=a6 (A c w):=by ext m;refine av (by simpa[A,az] using (gX w).symm) (λai=>by simp[A,S]) m
change S c (a6.symm (A c (S c (a6 (A c w)))))=w;rw[iM];ext ai;simp[A,S]}
 right_inv:=λw=>by{
have iM:A c (S c (a6.symm (A c w)))=a6.symm (A c w):=by ext m;refine av (by simpa[A,az] using (iI w).symm) (λai=>by simp[A,S]) m
change S c (a6 (A c (S c (a6.symm (A c w)))))=w;rw[iM];ext ai;simp[A,S]}}
have i7:∀w:u l c,a6 (A c w)=A c (bq w):=λw=>by ext m;refine av (by simpa[A,az] using gX w) (λai=>by simp[A,bq,S]) m
have lB:∀f:ac (Fin c) l,aF (q a6) (a3 aP f)=a3 aP (aF (q bq) f):=by{
intro f;induction f using fU with
| C i=>simp[linSubst_C]
| add gi oA aC cd=>simp[bY,aC,cd]
| mul_X gi d aC=>{
rw[aL,aL,aL,aC];congr 1;rw[rename_X,<-ec (K:=l) d.castSucc,eS]
have hR:(Z d.castSucc (1:l):u l (c+1))=A c (Z d 1):=by ext m;refine av (by simp[A,b8 (aO d).symm]) (λai=>by simp[A,dr,b9]) m
rw[show (q a6) (Z d.castSucc 1)=A c (bq (Z d 1)) by rw[hR];exact i7 _,<-ec (K:=l) d,eS,aL];congr 1;exact(jG (bq (Z d 1))).symm}}
have nR:∀(I:an (Fin c)),aV (q a6) (I.map am)=P (aV (q bq) I):=by{
intro I
have gW:∀(ai:ae (u l c)) (bB:W l c),bm (ai.map (A c)) (P bB)=P (bm ai bB):=λai bB=>by{
induction ai with
| nil=>simp[bm]
| cons w fd dR=>{
simp only[a9,bm,i8,dR];funext y;simp only[G,P]
by_cases bp:o c∈y
{simp only[bp,↓reduceIte,bO,show A c w (o c)=0 by simp[A],cq,bH,aW,aJ];refine bo λd _=>by rw[show gR G (P bB) (fd.map (A c))=P (gR G bB fd) from dR];simp only[N,P];by_cases bK:d.castSucc∈y<;>simp[bK,a2.mpr ⟨(aO d).symm,bp⟩]}
{
simp only[bp,↓reduceIte,bO,show A c w (o c)=0 by simp[A],cq,bH,aW,aJ,bN,bt]
refine aH rfl λd _=>?_;simp only[show A c w d.castSucc=w d by simp[A],N,aO,bp,↓reduceIte]
by_cases bK:d.castSucc∈y
{
have eu:d∈af.filter (λm:Fin c=>m.castSucc∈y):=by simp[bK]
have fC:af.filter (λm:Fin c=>m.castSucc∈y.erase d.castSucc)=(af.filter (λm:Fin c=>m.castSucc∈y)).erase d:=by ext m;simp[b9]
have l5:o c ∉ y.erase d.castSucc:=λJ=>bp (dV J)
have gc:((y.erase d.castSucc).filter (.<d.castSucc)).card=(((af.filter (λm:Fin c=>m.castSucc∈y)).erase d).filter (.<d)).card:=by{
refine hh (λm ax=>⟨m.val,jy (ad.mp ax).2 d.2⟩) ?_ ?_ ?_
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩
simp only[ad,a2,aB,dl];refine⟨⟨λbf=>(a2.mp cI).1 (Fin.ext (by simpa using au Fin.val bf)),?_⟩,cQ⟩;simpa[hm] using dV cI}
{intro a _ b _ J;exact Fin.ext (by simpa using au Fin.val J)}
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩
rcases a2.mp cI with⟨fa,e2⟩
exact⟨m.castSucc,ad.mpr ⟨a2.mpr ⟨by intro bf;exact fa (b9.mp bf),(ad.mp e2).2⟩,cQ⟩,rfl⟩}}
rw[show gR G (P bB) (fd.map (A c))=P (gR G bB fd) from dR];simp only[bK,eu,P,l5,fC,↓reduceIte,ah,gc,aL,de,dS,bV,eN]}
{
have eu:d ∉ af.filter (λm:Fin c=>m.castSucc∈y):=by simp[bK]
simp[bK,eu]}}}}
have lZ:aV (q a6) (I.map am)=bm (((I.sort (.<=·)).map (λd=>bq (Z d 1))).map (A c)) (P (b7 l c)):=by{
have mb:P (b7 l c)=b7 l (c+1):=by{
funext y;simp only[P,b7]
by_cases bp:o c∈y
{simp only[bp,↓reduceIte,show y≠∅ from λJ=>by rw[J] at bp;simp at bp,↓reduceIte]}
{
by_cases eD:y=∅
{subst eD;simp}
{
have fP:af.filter (λm:Fin c=>m.castSucc∈y)≠∅:=by{obtain⟨e,a4⟩:=hF.mpr eD;have hs:e≠o c:=λJ=>bp (J ▸ a4);exact hF.mp ⟨⟨e.val,f9 (k9 e) (λd8=>hs (Fin.ext d8))⟩,by simp[hm,a4]⟩}
simp[bp,eD,fP]}}}
rw[mb];unfold aV;congr 1
have ng:(I.map am).sort (.<=·)=(I.sort (.<=·)).map aP:=by{
refine ei.eq_of_pairwise (λ_ _ _ _ aC cd=>dk aC cd) (gA _ _) ?_ ?_
{exact(gA I (.<=·)).map _ λ_ _ J=>J}
{
have kB:(I.map am).toList.Perm (I.toList.map aP):=by{refine(jY (kj _) (I.nodup_toList.map (ck c))).mpr λe=>?_;simp[kA]}
exact(iD _ _).trans (kB.trans ((iD _ _).symm.map _))}}
rw[ng,b1,b1];refine g7 λd _=>?_
have hR:(Z d.castSucc (1:l):u l (c+1))=A c (Z d 1):=by ext m;refine av (by simp[A,b8 (aO d).symm]) (λai=>by simp[A,dr,b9]) m
change a6 (Z d.castSucc 1)=A c (bq (Z d 1));rw[hR,i7]}
rw[lZ,gW,aV];rfl}
have mA:Q (q a6) (P cO)=P (Q (q bq) cO):=by{
unfold Q
have op:∀y:an (Fin (c+1)),O (aF (q a6) (P cO y)) (aV (q a6) y)=if o c∈y then 0 else
 P (O (aF (q bq) (cO (af.filter λm:Fin c=>m.castSucc∈y))) (aV (q bq) (af.filter λm:Fin c=>m.castSucc∈y))):=λy=>by{
by_cases bp:o c∈y
{funext K;simp[bp,P,O]}
{
simp only[bp,↓reduceIte,P,lB]
have nd:y=(af.filter λm:Fin c=>m.castSucc∈y).map am:=by ext e;simp only[bX,ad,aB,dl,dK];exact⟨λa4=>⟨⟨e.val,f9 (k9 e) (λd8=>bp (by convert a4 using 1;exact(Fin.ext d8).symm))⟩,by simpa[hm] using a4,Fin.ext rfl⟩,λ⟨_,ax,bf⟩=>bf ▸ ax⟩
conv_lhs=>rw[nd]
rw[nR];funext K;simp only[O,P];split_ifs with bK
{simp}
{simp only[bK,↓reduceIte,aL];simp[P,bK]}}}
rw[aH rfl (λy _=>op y)];rw[show (∑y:an (Fin (c+1)),if o c∈y then (0:W l (c+1)) else P (O (aF (q bq) (cO (af.filter λm:Fin c=>m.castSucc∈y))) (aV (q bq) (af.filter λm:Fin c=>m.castSucc∈y))))=∑y∈af.filter (λy:an (Fin (c+1))=>o c ∉ y),P (O (aF (q bq) (cO (af.filter λm:Fin c=>m.castSucc∈y))) (aV (q bq) (af.filter λm:Fin c=>m.castSucc∈y))) by rw[kx];exact aH rfl λy _=>by by_cases J:o c∈y<;>simp[J]]
have m5:(af.sum λI:an (Fin c)=>P (O (aF (q bq) (cO I)) (aV (q bq) I)))=P (af.sum λI:an (Fin c)=>O (aF (q bq) (cO I)) (aV (q bq) I)):=by funext K;simp only[aJ,P];split_ifs<;>simp[bN]
rw[<-m5]
refine cE (s:=af.filter λy:an (Fin (c+1))=>o c ∉ y) (t:=af) (λy _=>af.filter λm:Fin c=>m.castSucc∈y) (λ_ _=>aB _) (λdv nY oF ni bf=>by ext e;refine av (by simp[(ad.mp nY).2,(ad.mp ni).2]) (λai=>by simpa[nu] using nu.mp bf ai) e) (λI _=>⟨I.map am,by simp[aO],by ext m;simp[b9]⟩) (λ_ _=>rfl)}
have jO:dh.map (q bq)=ar:=by{
have mh:a8.map (q a6)=aT:=by simp[a8,aT,a6,b1,cK]
have jS:(a8.filter λe=>decide (e∈D l c)).map (q a6)=aT.filter λe=>decide (e∈D l c):=by{
have f8:∀e:u l (c+1),a6 e∈D l c ↔ e∈D l c:=λe=>
 ⟨λa4=>by{
have ew:A c (S c (a6 e))=a6 e:=by ext m;refine av (by simpa[A,az] using a4.symm) (λai=>by simp[A,S]) m
rw[<-a6.symm_apply_apply e,<-ew];exact iI _},
λa4=>by{
have ew:A c (S c e)=e:=by ext m;refine av (by simpa[A,az] using a4.symm) (λai=>by simp[A,S]) m
rw[<-ew];exact gX _}⟩
rw[<-mh];induction a8 with
| nil=>simp
| cons a t d9=>{
simp only[br,a9]
by_cases ep:a∈D l c
{
have hM:(q a6) a∈D l c:=(f8 a).mpr ep
rw[aw (decide_eq_true ep),a9,aw (decide_eq_true hM),d9]}
{rw[al (by simp[ep]),al (by simp[mt (f8 a).mp ep]),d9]}}}
simp only[dh,ar,ab,b1] at jS ⊢;rw[<-jS,b1];refine g7 λe a4=>?_;have nn:e∈D l c:=cf (co.mp a4).2
have ew:A c (S c e)=e:=by ext m;refine av (by simpa[A,az] using nn.symm) (λai=>by simp[A,S]) m
change bq (S c e)=S c (a6 e);simp[bq,ew]}
let dD:W l c:=(ch^3*cr^3)•Q (q bq) cO
have hf:dD∈Y (F 3 ar) (n-5) (h-1):=ay _ _ (by{have ax:=bW (q bq) bq.surjective (F 3 dh) (n-5) (h-1) iV;rw[bT,jO] at ax;exact ax})
have fW:M dD=0:=by rw[bU,cj,jB,cL,cb]
have lf:(F 3 aT).Perm (F 3 (bz::aY::ar.map (A c))):=by{
have lg:∀iY iR:ae (u l (c+1)),iY.Perm iR->(F 3 iY).Perm (F 3 iR):=λ_ _ cT=>by induction cT with
 | nil=>simp[F]
 | cons e _ kD=>simpa[F] using kD.append_left [e,e,e]
 | swap e bg ai=>simp only[ef,<-kG];exact ei.append_right _ kf
 | trans _ _ mN ln=>exact mN.trans ln
exact lg _ _ fi}
have jk:aK (F 3 aT) (D l c)=C (ch^3*cr^3)*(V T^3*V v^3):=by{
unfold aK;have cT:=(lf.filter (λe=>decide (e ∉ D l c))).map V;rw[cT.prod_eq]
have hO:(F 3 (ar.map (A c))).filter (λe=>decide (e ∉ D l c))=[]:=by{
induction ar with
| nil=>simp[F]
| cons e fd dR=>simp[F,kC,az,A,dR]}
have my:bz ∉ D l c:=by simp[ey,az,dA,eg]
have n0:aY ∉ D l c:=by simp[eB,az,d6,ed]
have lU:F 3 (bz::aY::ar.map (A c))=[bz,bz,bz,aY,aY,aY]++F 3 (ar.map (A c)):=rfl;rw[lU,kC,hO,List.append_nil]
have mq:[bz,bz,bz,aY,aY,aY].filter (λe=>decide (e ∉ D l c))=[bz,bz,bz,aY,aY,aY]:=by simp[br,my,n0]
rw[mq];simp only[a9,ic,ho,nM,ci,ey,eB,i6,aL,de];ring}
have m3:Q (q aD.symm) (O (aK ((F 3 x).map (q aD)) (D l c)) (P cO))=Q (q H.symm) (O (V T^3*V v^3) (P dD)):=by{
have aC:Q (q a6) (O (aK ((F 3 x).map (q aD)) (D l c)) (P cO))=O (V T^3*V v^3) (P dD):=by{
rw[e6,mA]
have mB:aF (q a6) (aK ((F 3 x).map (q aD)) (D l c))=aK (F 3 aT) (D l c):=by{
unfold aK
have m2:(((F 3 x).map (q aD)).filter λe=>decide (e ∉ D l c)).map (q a6)=(F 3 aT).filter λe=>decide (e ∉ D l c):=by{
have j3:((F 3 x).map (q aD)).map (q a6)=F 3 aT:=by rw[bT,bT];simp[aT,a6,b1,cK]
have f8:∀e:u l (c+1),a6 e∈D l c ↔ e∈D l c:=λe=>
 ⟨λa4=>by{
have ew:A c (S c (a6 e))=a6 e:=by ext m;refine av (by simpa[A,az] using a4.symm) (λai=>by simp[A,S]) m
rw[<-a6.symm_apply_apply e,<-ew];exact iI _},
λa4=>by{
have ew:A c (S c e)=e:=by ext m;refine av (by simpa[A,az] using a4.symm) (λai=>by simp[A,S]) m
rw[<-ew];exact gX _}⟩
rw[<-j3];clear j3;generalize (F 3 x).map (q aD)=M1'
induction M1' with
| nil=>simp
| cons a t d9=>{
simp only[br,a9]
by_cases ep:a∈D l c
{
have hM:(q a6) a∈D l c:=(f8 a).mpr ep
rw[al (by simp[ep]),al (by simp;exact hM),d9]}
{rw[aw (by simp[ep]),aw (by simp[mt (f8 a).mp ep]),a9,d9]}}}
rw[map_list_prod,b1,<-m2,b1];congr 1;exact g7 λe _=>eS (q a6) e}
rw[mB,jk];funext y;simp only[O,dD,P,bi,bs,<-ds];split_ifs<;>simp[aL,de]<;>ring}
have m0:Q (q H.symm) (Q (q a6) (O (aK ((F 3 x).map (q aD)) (D l c)) (P cO)))=Q (q aD.symm) (O (aK ((F 3 x).map (q aD)) (D l c)) (P cO)):=by rw[i2];congr 1;ext e;simp[a6]
rw[<-aC,m0]}
let a:u l c:=S c T;let bS:u l c:=S c v;let J:u l c:=a-bS;have he:J≠0:=sub_ne_zero.mpr kt;have mZ:J∈ce:=bQ _ e9.2.1 e9.2.2
have iT:J ∉ aZ ar:=λiW=>by{
rcases e9.1 with⟨_,hW⟩|⟨g1,_⟩
{exact he (by simpa[hW] using iW)}
{
have fH:J∈(⊥:aj l (u l c)):=g1 ▸ (⟨mZ,iW⟩:J∈ce ⊓ aZ ar)
exact he ((eG _).mp fH)}}
have kO:2*5*(h-1)=2*(n-5)+5*ak ar:=by rw[k4];omega
have jV:¬aS (F 3 ar) (n-5) (h-1) dD:=λfu=>by{
have gG:ch^3*cr^3≠0:=ij (fe 3 eg) (fe 3 ed)
have gN:aS (F 3 ar) (n-5) (h-1) (Q (q bq) cO):=by{
by_cases fK:h-1=0
{
simp only[aS,fK,↓reduceIte] at fu ⊢
exact(smul_eq_zero.mp fu).resolve_left gG}
{
simp only[aS,fK,↓reduceIte] at fu ⊢
obtain⟨h4,ia,h7⟩:=fu;exact⟨(ch^3*cr^3)⁻¹•h4,ay _ _ ia,by rw[bU,h7,bu,b4 gG,bI]⟩}}
apply mI
by_cases fK:h-1=0
{
simp only[aS,fK,↓reduceIte] at gN ⊢
rw[<-cY bq cO,gN,cL]}
{
simp only[aS,fK,↓reduceIte] at gN ⊢
obtain⟨h4,ia,h7⟩:=gN;refine⟨Q (q bq.symm) h4,?_,by rw[cj,h7,cY]⟩;have ax:=bW (q bq.symm) bq.symm.surjective _ (n-5) (h-1-1) ia;rw[bT,show ar.map (q bq.symm)=dh by rw[<-jO,b1];simp[cK,bq.symm_apply_apply]] at ax;exact ax}}
have lx:∀cJ:aj l (u l c),U l cJ+1=c->2<=z ar cJ:=by{
intro cJ f4;by_contra dj;push Not at dj
by_cases cN:z ar cJ=0
{
cases c with
| zero=>simp at f4
| succ i5=>exact gk _ (aX 3 dc) cJ f4 (by rw[bc,cN,ag]) ⟨dD,hf,fW,jV⟩}
{
cases c with
| zero=>simp at f4
| succ i5=>exact gE (by decide) ar dc (eQ i5 (by omega)) cJ f4 (by omega) (by omega) ⟨dD,hf,fW,jV⟩}}
obtain⟨L,jh,hQ,dH,lM⟩:=(lO c (by omega) ar dc eH lx (n-5) (h-1) kO ce iK e9.1).1 dD hf fW a e9.2.1 bS e9.2.2;let cs (i k:ℕ):W l (c+1):=(aU i*aU k)•O (V T^(3-i)*V v^(3-k)) (P (L i k))
let fN:W l (c+1):=
cs 1 0+cs 0 1+cs 2 0+cs 1 1+cs 0 2+
cs 3 0+cs 2 1+cs 1 2+cs 0 3+cs 3 1+cs 2 2+cs 1 3
let fQ:W l (c+1):=cs 0 0+fN
have jn:cs 0 0=O (V T^3*V v^3) (P dD):=by simp[cs,aU,jh]
have i4:Y (F 3 (T::v::ar.map (A c)))=Y (F 3 aT):=by{
funext w' j';ext bB
have k7:∀e∈F 3 (T::v::ar.map (A c)),e≠0:=aX 3 λe a4=>by{
rcases c1.mp a4 with rfl | f1
{exact λbM=>by have:=ao bM (o c);simp[dA] at this}
{
rcases c1.mp f1 with rfl | ou
{exact λbM=>by have:=ao bM (o c);simp[d6] at this}
{
obtain⟨bg,cP,rfl⟩:=ba.mp ou
exact λbM=>dc bg cP (by ext ai;simpa[A] using ao bM ai.castSucc)}}}
rw[bL _ k7,bL _ (aX 3 g4)]
have oi:∀cy:aj l (u l (c+1)),z (F 3 (T::v::ar.map (A c))) cy=z (F 3 aT) cy:=λcy=>by{
simp only[bc];congr 1;have iZ:=(fi.filter (λe=>decide (e ∉ cy))).length_eq;simp only[z] at iZ ⊢;have k5:ch•T ∉ cy ↔ T ∉ cy:=not_congr ⟨λJ=>by simpa[bu,b4 eg] using ay cy ch⁻¹ J,λJ=>ay cy ch J⟩;have kd:cr•v ∉ cy ↔ v ∉ cy:=not_congr ⟨λJ=>by simpa[bu,b4 ed] using ay cy cr⁻¹ J,λJ=>ay cy cr J⟩
have nf:((T::v::ar.map (A c)).filter (λe=>decide (e ∉ cy))).length=((bz::aY::ar.map (A c)).filter (λe=>decide (e ∉ cy))).length:=by{
simp only[br,ey,eB]
by_cases fs:T∈cy<;>by_cases d8:v∈cy<;>simp[fs,d8,show ch•T∈cy ↔ T∈cy from not_iff_not.mp k5,show cr•v∈cy ↔ v∈cy from not_iff_not.mp kd]}
exact nf.trans iZ.symm}
simp only[oi]}
have kI:∀i k,i<=3->k<=3->i+k<=4->1<=i+k->cs i k∈Y (F 3 aT) (n+1) (h-1):=λi k ii dT h5 aC=>by rw[<-ao (ao i4 (n+1)) (h-1)];refine ay _ _ ?_;have ax:=lw ar dc T v dA d6 (show 3-i<=3 by omega) (show 3-k<=3 by omega) (by omega) (hQ i k h5);convert ax using 2;omega
have mF:fN∈Y (F 3 aT) (n+1) (h-1):=by have ax:∀i k,i<=3->k<=3->i+k<=4->1<=i+k->cs i k∈Y (F 3 aT) (n+1) (h-1):=kI;dsimp[fN];exact aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (aE _ (ax 1 0 (by omega) (by omega) (by omega) (by omega)) (ax 0 1 (by omega) (by omega) (by omega) (by omega))) (ax 2 0 (by omega) (by omega) (by omega) (by omega))) (ax 1 1 (by omega) (by omega) (by omega) (by omega))) (ax 0 2 (by omega) (by omega) (by omega) (by omega))) (ax 3 0 (by omega) (by omega) (by omega) (by omega))) (ax 2 1 (by omega) (by omega) (by omega) (by omega))) (ax 1 2 (by omega) (by omega) (by omega) (by omega))) (ax 0 3 (by omega) (by omega) (by omega) (by omega))) (ax 3 1 (by omega) (by omega) (by omega) (by omega))) (ax 2 2 (by omega) (by omega) (by omega) (by omega))) (ax 1 3 (by omega) (by omega) (by omega) (by omega))
let hK:W l c:=G a (L 2 2)+G bS (L 3 1);let dF:W l c:=G a (L 1 3)+G bS (L 2 2);have ll:dF=-hK:=gZ lM
have mm:∀(f:W l c) (d:Fin c),N d.castSucc (P f)=P (N d f):=λf d=>by{
funext y;simp only[N,P]
by_cases bp:o c∈y
{simp[bp,aO,show o c∈y.erase d.castSucc from a2.mpr ⟨(aO d).symm,bp⟩]}
{
by_cases bK:d.castSucc∈y
{
have eu:d∈af.filter (λm:Fin c=>m.castSucc∈y):=by simp[bK]
have fC:af.filter (λm:Fin c=>m.castSucc∈y.erase d.castSucc)=(af.filter (λm:Fin c=>m.castSucc∈y)).erase d:=by ext m;simp[b9]
have gc:((y.erase d.castSucc).filter (.<d.castSucc)).card=(((af.filter (λm:Fin c=>m.castSucc∈y)).erase d).filter (.<d)).card:=by{
refine hh (λm ax=>⟨m.val,jy (ad.mp ax).2 d.2⟩) ?_ ?_ ?_
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩
simp only[ad,a2,aB,dl];refine⟨⟨λbf=>(a2.mp cI).1 (Fin.ext (by simpa using au Fin.val bf)),by simpa[hm] using dV cI⟩,cQ⟩}
{intro ja _ j4 _ bf;exact Fin.ext (by simpa using au Fin.val bf)}
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩;rcases a2.mp cI with⟨fa,e2⟩
exact⟨m.castSucc,ad.mpr ⟨a2.mpr ⟨λbf=>fa (b9.mp bf),(ad.mp e2).2⟩,cQ⟩,rfl⟩}}
have kr:o c ∉ y.erase d.castSucc:=λax=>bp (dV ax);simp only[bp,bK,eu,kr,fC,↓reduceIte,ah,gc,aL,de,dS,bV,eN]}
{simp[bp,bK]}}}
have j1:∀(w:u l c) (f:W l c),∑d:Fin c,N d.castSucc (O (C (w d)) (P f))=P (G w f):=λw f=>by{
funext y;simp only[aJ,G,P]
by_cases bp:o c∈y
{simp only[bp,↓reduceIte,aJ];exact bo λd _=>by simp only[N];by_cases bK:d.castSucc∈y<;>simp[bK,O,P,a2.mpr ⟨(aO d).symm,bp⟩]}
{
simp only[bp,↓reduceIte,bN,aL,eN]
refine aH rfl λd _=>?_;have gW:=ao (mm f d) y;simp only[N,O,P,bp,↓reduceIte] at gW ⊢
by_cases bK:d.castSucc∈y
{
have ip:o c ∉ y.erase d.castSucc:=λax=>bp (dV ax)
have eu:d∈af.filter (λm:Fin c=>m.castSucc∈y):=by simp[bK]
simp only[bK,ip,eu,↓reduceIte] at gW ⊢
have lE:ah l d.castSucc (y.erase d.castSucc)=ah l d ((af.filter λm:Fin c=>m.castSucc∈y).erase d):=by{
have fC:af.filter (λm:Fin c=>m.castSucc∈y.erase d.castSucc)=(af.filter λm:Fin c=>m.castSucc∈y).erase d:=by ext m;simp[b9]
have gc:((y.erase d.castSucc).filter (.<d.castSucc)).card=(((af.filter λm:Fin c=>m.castSucc∈y).erase d).filter (.<d)).card:=by{
refine hh (λm ax=>⟨m.val,jy (ad.mp ax).2 d.2⟩) ?_ ?_ ?_
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩
refine ad.mpr ⟨a2.mpr ⟨λbf=>(a2.mp cI).1 (Fin.ext (by simpa using au Fin.val bf)),by simpa[hm] using dV cI⟩,cQ⟩}
{intro ja _ j4 _ bf;exact Fin.ext (by simpa using au Fin.val bf)}
{
intro m ax;rcases ad.mp ax with⟨cI,cQ⟩;rcases a2.mp cI with⟨fa,e2⟩
exact⟨m.castSucc,ad.mpr ⟨a2.mpr ⟨λbf=>fa (b9.mp bf),(ad.mp e2).2⟩,cQ⟩,rfl⟩}}
simp only[ah,gc]}
have kX:af.filter (λh:Fin c=>h.castSucc∈y.erase d.castSucc)=(af.filter λh:Fin c=>h.castSucc∈y).erase d:=by ext m;simp[b9]
rw[lE,kX,aL,eN];ring}
{
have eu:d ∉ af.filter (λm:Fin c=>m.castSucc∈y):=by simp[bK]
simp[bK,eu]}}}
have lS:∀d:Fin c,aA d.castSucc (V T)=C (a d):=λd=>by simp[hd,a,S]
have nP:∀d:Fin c,aA d.castSucc (V v)=C (bS d):=λd=>by simp[hd,bS,S]
have dt:∀i k,i<=3->k<=3->N (o c) (M (cs i k))=N (o c) ((aU i*aU k)•(O (V T^(3-i)*V v^(3-k)) (P (M (L i k)))+(if i<3 then O (C ((3-i:ℕ):l)*V T^(2-i)*V v^(3-k)) (P (G a (L i k))) else 0)+(if k<3 then O (C ((3-k:ℕ):l)*V T^(3-i)*V v^(2-k)) (P (G bS (L i k))) else 0))):=by{
intro i k ii dT;have kZ:∀(i:l) (bB:W l (c+1)),N (o c) (i•bB)=i•N (o c) bB:=λi bB=>by funext y;simp[N,bs];split_ifs<;>ring
simp only[cs,bU,kZ];congr 1;rw[fJ,e8,bO];have ks:N (o c) (N (o c) (O (aA (o c) (V T^(3-i)*V v^(3-k))) (P (L i k))))=0:=gK _ _;have iU:=eJ (K:=l) (o c);rw[iU,iU,ks,aW]
have l2:N (o c) (∑d:Fin c,N d.castSucc (O (aA d.castSucc (V T^(3-i)*V v^(3-k))) (P (L i k))))=N (o c) ((if i<3 then O (C ((3-i:ℕ):l)*V T^(2-i)*V v^(3-k)) (P (G a (L i k))) else 0)+(if k<3 then O (C ((3-k:ℕ):l)*V T^(3-i)*V v^(2-k)) (P (G bS (L i k))) else 0)):=by{
congr 1
have kK:∀d:Fin c,aA d.castSucc (V T^(3-i)*V v^(3-k))=(if i<3 then C ((3-i:ℕ):l)*V T^(2-i)*V v^(3-k)*C (a d) else 0)+(if k<3 then C ((3-k:ℕ):l)*V T^(3-i)*V v^(2-k)*C (bS d) else 0):=λd=>by{
rw[eW,pderiv_pow,pderiv_pow,lS,nP]
have aC:((3-i:ℕ):ac (Fin (c+1)) l)*V T^(3-i-1)*C (a d)*V v^(3-k)=if i<3 then C ((3-i:ℕ):l)*V T^(2-i)*V v^(3-k)*C (a d) else 0:=by{
by_cases dj:i<3
{simp only[dj,↓reduceIte,show 3-i-1=2-i by omega,map_natCast];ring}
{simp[dj,show 3-i=0 by omega]}}
have cd:V T^(3-i)*(((3-k:ℕ):ac (Fin (c+1)) l)*V v^(3-k-1)*C (bS d))=if k<3 then C ((3-k:ℕ):l)*V T^(3-i)*V v^(2-k)*C (bS d) else 0:=by{
by_cases dj:k<3
{simp only[dj,↓reduceIte,show 3-k-1=2-k by omega,map_natCast];ring}
{simp[dj,show 3-k=0 by omega]}}
rw[aC,cd]}
have nb:∀(p j:ac (Fin (c+1)) l) (bB:W l (c+1)),O (p+j) bB=O p bB+O j bB:=λp j bB=>by funext y;simp only[O,bj,gh]
have nX:∑d:Fin c,N d.castSucc (O (aA d.castSucc (V T^(3-i)*V v^(3-k))) (P (L i k)))=(∑d:Fin c,N d.castSucc (O (if i<3 then C ((3-i:ℕ):l)*V T^(2-i)*V v^(3-k)*C (a d) else 0) (P (L i k))))+(∑d:Fin c,N d.castSucc (O (if k<3 then C ((3-k:ℕ):l)*V T^(3-i)*V v^(2-k)*C (bS d) else 0) (P (L i k)))):=by rw[<-c6];refine aH rfl λd _=>?_;rw[kK d,nb,eJ]
rw[nX]
have jj:∀(p:ac (Fin (c+1)) l) (f:Fin c->W l (c+1)),O p (∑d:Fin c,f d)=∑d:Fin c,O p (f d):=λp f=>by funext y;simp only[O,aJ,bt]
have jw:∀(bB:W l (c+1)),O 0 bB=0:=λbB=>by funext y;simp only[O,cq,aM]
have i9:∀(p j:ac (Fin (c+1)) l) (bB:W l (c+1)),O p (O j bB)=O (p*j) bB:=λp j bB=>by funext y;simp only[O,bk]
congr 1
{
by_cases dj:i<3
{
simp only[dj,↓reduceIte]
rw[<-j1 a (L i k),jj]
exact aH rfl λd _=>by rw[<-iH,i9]}
{simp only[dj,↓reduceIte,jw,f7,g2]}}
{
by_cases dj:k<3
{
simp only[dj,↓reduceIte]
rw[<-j1 bS (L i k),jj]
exact aH rfl λd _=>by rw[<-iH,i9]}
{simp only[dj,↓reduceIte,jw,f7,g2]}}}
rw[eJ,l2];simp only[eJ]
abel}
have jE:N (o c) (M fQ)=N (o c) (P (O (V J) dF)):=by{
have l0:N (o c) (M fQ)=N (o c) (O (V v) (P hK)+O (V T) (P dF)):=by{
simp only[fQ,fN,b2,eJ];rw[dt 0 0 (by omega) (by omega),dt 1 0 (by omega) (by omega),dt 0 1 (by omega) (by omega),dt 2 0 (by omega) (by omega),dt 1 1 (by omega) (by omega),dt 0 2 (by omega) (by omega),dt 3 0 (by omega) (by omega),dt 2 1 (by omega) (by omega),dt 1 2 (by omega) (by omega),dt 0 3 (by omega) (by omega),dt 3 1 (by omega) (by omega),dt 2 2 (by omega) (by omega),dt 1 3 (by omega) (by omega)];simp only[<-eJ];congr 1;have na:M (L 0 0)=0:=by rw[jh,fW]
simp only[na,dH 1 0 (by omega) (by omega),dH 0 1 (by omega) (by omega),dH 2 0 (by omega) (by omega),dH 1 1 (by omega) (by omega),dH 0 2 (by omega) (by omega),dH 3 0 (by omega) (by omega),dH 2 1 (by omega) (by omega),dH 1 2 (by omega) (by omega),dH 0 3 (by omega) (by omega),dH 3 1 (by omega) (by omega),dH 2 2 (by omega) (by omega),dH 1 3 (by omega) (by omega)];funext y;have kR:∀(i:l) (f:W l (c+1)),i•f=O (C i) f:=λi f=>by funext K;simp[O,bs,<-ds]
simp only[aU,hK,dF,kR,show (0:ℕ)<1 by omega,show (0:ℕ)<2 by omega,show (0:ℕ)<3 by omega,
 show (1:ℕ)<3 by omega,show (2:ℕ)<3 by omega,
 show¬((0:ℕ)<0) by omega,show¬((3:ℕ)<3) by omega,
 ↓reduceIte,Nat.reduceSub,Nat.reduceAdd,
 show ((1:ℕ):l)=1 by change (1:l)=1;rfl,
 show ((2:ℕ):l)=2 by change (2:l)=2;rfl,
 show ((3:ℕ):l)=3 by change (3:l)=3;rfl,
 bj,cM,cz,aM,
 O,P,bY,fh,dS,bH,
 ag,cq,aW,aQ,cB,dQ,bA]
by_cases eD:o c∈y
{simp[eD]}
{
simp only[eD,↓reduceIte,bY,fh,dS,bH,ag,cq,aW,aQ,cB,dQ,bA,<-aL,<-jv]
let cn:an (Fin c):=af.filter λm:Fin c=>m.castSucc∈y;exact mU (V T) (V v) (a3 aP (G a (L 0 0) cn)) (a3 aP (G a (L 1 0) cn)) (a3 aP (G a (L 0 1) cn)) (a3 aP (G a (L 2 0) cn)) (a3 aP (G a (L 1 1) cn)) (a3 aP (G a (L 0 2) cn)) (a3 aP (G a (L 3 0) cn)) (a3 aP (G a (L 2 1) cn)) (a3 aP (G a (L 1 2) cn)) (a3 aP (G a (L 0 3) cn)) (a3 aP (G a (L 2 2) cn)) (a3 aP (G a (L 1 3) cn)) (a3 aP (G bS (L 0 0) cn)) (a3 aP (G bS (L 1 0) cn)) (a3 aP (G bS (L 0 1) cn)) (a3 aP (G bS (L 2 0) cn)) (a3 aP (G bS (L 1 1) cn)) (a3 aP (G bS (L 0 2) cn)) (a3 aP (G bS (L 3 0) cn)) (a3 aP (G bS (L 2 1) cn)) (a3 aP (G bS (L 1 2) cn)) (a3 aP (G bS (L 0 3) cn)) (a3 aP (G bS (L 3 1) cn)) (a3 aP (G bS (L 2 2) cn))}}
rw[l0];congr 1
have no:V T-V v=a3 aP (V J):=by{
rw[jG]
have dT:T-v=A c J:=by ext m;refine av (by simp[A,dA,d6]) (λgB=>by simp[A,J,a,bS,S]) m
rw[<-mQ,dT]}
rw[ll];funext y;simp only[bj,cz,O,P];split_ifs
{simp}
{rw[aL,dS,<-no];ring}}
have fV:dF∈Y (F 3 ar) n h:=by have aC:=cm (F 3 ar) (aX 3 dc) a (hQ 1 3 (by omega));have cd:=cm (F 3 ar) (aX 3 dc) bS (hQ 2 2 (by omega));have lN:5<=n:=iC;exact aE _ (by rw[show n-5+1+3+1=n by omega,show h-1+1=h by omega] at aC;exact aC) (by rw[show n-5+2+2+1=n by omega,show h-1+1=h by omega] at cd;exact cd)
have ku:O (V J) dF∈Y (F 3 (J::ar)) (n+1) h:=by{
have mE:∀e∈F 3 (J::ar),e≠0:=aX 3 λe a4=>by rcases c1.mp a4 with rfl | f1;exact he;exact dc e f1
rw[bL _ mE]
refine⟨λI h0=>by simp[O,fV.1 I h0],
 λoG=>by rw[fV.2.2 (by omega)];funext I;simp[O],
 λI h0=>⟨by{
by_cases lF:h<=n
{exact(show 1+(n-h)=n+1-h by omega) ▸ (bZ J).mul (aR _ _ (fV.2.1 I))}
{rw[fV.2.2 (by omega)];change (V J*0).IsHomogeneous _;rw[ag];exact a1 _ _ _}},
 λcJ f4=>?_⟩⟩
have g8:=bx (F 3 ar) (n-h) cJ (fV.2.1 I);rw[bc] at g8 ⊢;rw[aI];have nl:c-U l cJ=1:=by omega
rw[nl] at g8;show aq cJ (n+1-h+1-3*((if J∈cJ then 0 else 1)+z ar cJ)) (V J*dF I)
by_cases iv:J∈cJ
{
rw[aw iv,aQ]
have ax:aq cJ (1+(n-h+1-3*z ar cJ)) (V J*dF I):=eh cJ (gD iv) g8;exact bd cJ (by omega) ax}
{
rw[al iv]
exact bd cJ (by omega) (bh cJ (V J) g8)}}
have j9:M (O (V J) dF)=0:=by{
have ga:N (o c) (M (P (O (V J) dF)))=0:=by{
have iQ:∀bB:W l (c+1),M (N (o c) bB)=-N (o c) (M bB):=λbB=>by simpa[ev] using cF (Z (o c) 1) bB
have cN:=au M jE;rw[iQ,iQ,d4,f7,bA] at cN;exact eU.mp cN.symm}
rw[e8,ev,go] at ga;funext I;have:=ga (I.map am) (by simp[aO]);rw[fb] at this;exact rename_injective _ (ck c) (by simpa using this)}
have oM:ak (J::ar)=ak ar-1:=jP dc eH iT
have jC:aS (F 3 (J::ar)) (n+1) h (O (V J) dF):=by{
by_contra hv;have n7:∀e∈J::ar,e≠0:=λe a4=>by rcases c1.mp a4 with rfl | f1;exact he;exact dc e f1
have:=eQ c (by omega) (J::ar) n7 (n+1) h ⟨O (V J) dF,ku,j9,hv⟩
have oE:1<=ak ar:=by have aC:=dL dc eH;have n4:¬a0 ar ⊤:=λf6=>iT (dE f6 trivial);have cd:=eH ⊤;simp[a0,aG,bF,a5] at aC cd n4 ⊢;omega
omega}
simp only[aS,show h≠0 by omega,↓reduceIte] at jC;obtain⟨h2,nQ,kN⟩:=jC
have lz:P h2∈Y (F 3 aT) (n+1) (h-1):=by rw[<-ao (ao i4 (n+1)) (h-1)];exact lG ar dc T v dA d6 nQ
let cX:W l (c+1):=-(fN-P h2);let dq:W l (c+1):=M (fQ-P h2);have gH:cX∈Y (F 3 aT) (n+1) (h-1):=bP _ (bQ _ mF lz)
have iX:M (cs 0 0)=dq+M cX:=by simp only[dq,cX,fQ,b2,cA,cc];abel
have nS:M (cs 0 0)∈Y (F 3 aT) (n+1) h:=by{
have J:=is (w:=n+1) gb (F 3 aT) (aX 3 g4) (by rw[bc,f2];omega) dD (by rw[bc,f2,dY];have lN:5<=n:=iC;rw[show n+1-3*2=n-5 by omega];exact hf) fW
have ob:O (aK (F 3 aT) (D l c)) (P dD)=(ch^3*cr^3)•cs 0 0:=by rw[jk,jn];funext y;simp[O,P,bs,<-ds];ring
rw[ob,bU] at J;have gG:ch^3*cr^3≠0:=ij (fe 3 eg) (fe 3 ed);have jL:=ay (Y (F 3 aT) (n+1) h) (ch^3*cr^3)⁻¹ J;rw[bu,b4 gG,bI] at jL;exact jL}
have hE:dq∈Y (F 3 aT) (n+1) h:=by have aC:dq=M (cs 0 0)-M cX:=eq_sub_of_add_eq iX.symm;rw[aC];exact bQ _ nS (by have:=c0 gH;rwa[show h-1+1=h by omega] at this)
have h9:M dq=0:=d4 _
have lD:G (H bv) dq=0:=by rw[d2,<-ev];simp only[dq,cA,mj,jE,e8,kN,bJ]
refine⟨Q (q H.symm) dq,by have ax:=bW (q H.symm) H.symm.surjective _ (n+1) h hE;rw[bT,show aT.map (q H.symm)=x by simp[aT,b1,cK,H.symm_apply_apply]] at ax;exact ax,
by rw[cj,h9,cL],
by rw[<-fx H bv,show Q (q H) (Q (q H.symm) dq)=dq from cY H.symm dq];exact lD,
Q (q H.symm) cX,
by have ax:=bW (q H.symm) H.symm.surjective _ (n+1) (h-1) gH;rw[bT,show aT.map (q H.symm)=x by simp[aT,b1,cK,H.symm_apply_apply]] at ax;exact ax,
by rw[m3,<-jn,cj,iX,fM,cj]⟩}}
have lW:∀(g9:ae (aj l (u l (c+1))×(u l (c+1)≃ₗ[l] u l (c+1))×W l c)),(∀t∈g9,t∈im)->∃cD∈Y (F 3 x) (n+1) h,M cD=0/\G bv cD=0/\∃db∈Y (F 3 x) (n+1) (h-1),(g9.map λt=>M (Q (q t.2.1.symm) (O (aK ((F 3 x).map (q t.2.1)) (D l c)) (P t.2.2)))).sum=cD+M db:=by{
intro g9;induction g9 with
| nil=>intro _;exact⟨0,ap _,a7,bl bv,0,ap _,by simp[a7]⟩
| cons t oL d9=>{
intro jW;obtain⟨dq,hE,h9,kw,cX,gH,aC⟩:=kU t (jW t (by simp));obtain⟨kk,kc,og,kz,mc,ol,cd⟩:=d9 λe a4=>jW e (by simp[a4])
exact⟨dq+kk,aE _ hE kc,by rw[b2,h9,og,aW],
 by rw[cG,kw,kz,aW],cX+mc,aE _ gH ol,
 by rw[a9,kY,aC,cd,b2];abel⟩}}
obtain⟨cD,hw,hq,iO,db,gS,l8⟩:=lW im (λ_ J=>J);exact⟨cD,hw,hq,iO,ov+db,aE _ ka gS,by rw[k3,l8,b2];abel⟩}
have oK:1<=h:=by{
by_contra cN;push Not at cN;have oR:h=0:=by omega
have gf:ak x=0:=by omega
have eZ:a0 x ⊤:=by have aC:=dL bn du;have cd:=du ⊤;simp[a0,aG,gf,bF,a5] at aC cd ⊢;omega
have f5:∃aY∈aN,aY≠0:=by by_contra dZ;push Not at dZ;have:aN=⊥:=ft.mpr λe a4=>dZ e a4;rw[this,eA] at eL;omega
obtain⟨aY,fE,fz⟩:=f5;exact gp ex fE fz (dE eZ trivial)}
refine⟨λα dU fw p cT j d3=>?_,λ_=>jl⟩
have iA:∀gO:l,∃gi:W l (c+1),gi∈Y (F 3 x) (n+1) h/\M gi=-G (p+gO•j) α/\G (p+gO•j) gi=0:=by{
intro gO;let fG:=p+gO•j
by_cases je:fG=0
{exact⟨0,ap _,by simp[fG,je,a7,fl],bl _⟩}
{
have l3:fG∈aN:=aE _ cT (ay _ _ d3)
have j8:=gp ex l3 je;obtain⟨lQ,_,_,gI,jZ,l1,mR⟩:=ie x bn du eK (eQ c (by omega)) fG j8 dU fw;have n1:M jZ=lQ-α:=by rw[mR];abel
refine⟨-G fG jZ,bP _ (by have J:=cm _ (aX 3 bn) fG l1;rwa[show h-1+1=h by omega] at J),by rw[cc,cF,n1,dN,cG,cv,gI,aQ,eX],
 by rw[cv,da,bA]⟩}}
obtain⟨hg,jR,j2,ls⟩:=iA 1;obtain⟨ez,hx,hn,mo⟩:=iA 2;obtain⟨fr,kp,ma,ow⟩:=iA 3;let fy:=hg-(2:l)•ez+fr;have mn:fy∈Y (F 3 x) (n+1) h:=aE _ (bQ _ jR (ay _ _ hx)) kp
have m7:M fy=0:=by simp only[fy,b2,cA,bU,j2,hn,ma,d0,dB];exact z5_hΔ_id (G p α) (G j α)
let dm:=p+(1:l)•j;let fB:=p+(2:l)•j;let fv:=p+(3:l)•j;obtain⟨cD,hw,hq,iO,db,gS,oy⟩:=jl dm (aE _ cT (ay _ _ d3)) fy mn m7;let dx:=hg-cD-M db;let eY:=-G dm db;have jN:dx∈Y (F 3 x) (n+1) h:=bQ _ (bQ _ jR hw) (by have:=c0 gS;rwa[show h-1+1=h by omega] at this);have jb:eY∈Y (F 3 x) (n+2) h:=bP _ (by have J:=cm _ (aX 3 bn) dm gS;rwa[show h-1+1=h by omega] at J)
have jU:M dx=-G dm α:=by simp only[dx,cA,j2,hq,d4,cB];exact rfl
have lX:M eY=-G dm dx:=by{
have aC:M db=hg-cD-dx:=by simp only[dx];abel
rw[cc,cF,eX,aC,dN,dN,cG,cG,cv,cv,ls,iO,bA,aW,aQ]}
have n3:G dm eY=0:=by simp[eY,cv,da]
have k6:dx-(2:l)•ez+fr=0:=by{
simp only[dx];have:hg-cD-M db-(2:l)•ez+fr=fy-(cD+M db):=by simp[fy];abel
rw[this,oy,bJ]}
let cC:=(2:l)•dx-ez;let cw:=ez-dx;have hV:cC∈Y (F 3 x) (n+1) h:=bQ _ (ay _ _ jN) hx;have it:cw∈Y (F 3 x) (n+1) h:=bQ _ hx jN
have hP:M cC=-G p α:=by simp only[cC,cA,bU,jU,hn,dm,d0,dB,bI];funext I;simp only[cM,cz,bi,bj,fg,cU,bu];simp only[show (2:l)=1+1 by rfl,dw,bI];abel
have hX:M cw=-G j α:=by simp only[cw,cA,hn,jU,dm,d0,dB,bI];funext I;simp only[cM,cz,bi,bj,two_smul];abel
have oc:cC+cw=dx:=by funext I;simp only[cC,cw,bj,cM,bi,two_smul];abel
have mv:cC+(2:l)•cw=ez:=by funext I;simp only[cC,cw,bj,cM,bi,gg,two_smul];abel
have ly:cC+(3:l)•cw=fr:=mV dx ez fr k6
have ih:∀(m:ℕ),1<=m->m<=4->∀rhs∈Y (F 3 x) (n+m) (h+1),M rhs=0->∃fp∈Y (F 3 x) (n+m) h,M fp=rhs:=by{
intro m cI oD rhs mg lT
have fu:aS (F 3 x) (n+m) (h+1) rhs:=by by_contra hv;have:=eQ (c+1) nq x bn (n+m) (h+1) ⟨rhs,mg,lT,hv⟩;omega
simpa[aS] using fu}
have ib:∀(i k:ℕ),i+k=2->∃fp∈Y (F 3 x) (n+2) h,M fp=-(if 0< i then G p (if i-1=1 then cC else cw) else 0)-(if 0<k then G j (if i=1 then cC else cw) else 0):=by{
intro i k h5;have jF:(i=2/\k=0)\/(i=1/\k=1)\/(i=0/\k=2):=by omega
refine ih 2 (by omega) (by omega) _ ?_ ?_
{
rcases jF with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
{
simp only[show (0:ℕ)<2 by omega,show¬(0:ℕ)<0 by omega,show (2:ℕ)-1=1 by omega,↓reduceIte,cB,bA]
exact bP _ (cm _ (aX 3 bn) p hV)}
{
simp only[show (0:ℕ)<1 by omega,show (1:ℕ)-1=0 by omega,show¬((0:ℕ)=1) by omega,↓reduceIte]
exact bQ _ (bP _ (cm _ (aX 3 bn) p it)) (cm _ (aX 3 bn) j hV)}
{
simp only[show (0:ℕ)<2 by omega,show¬(0:ℕ)<0 by omega,show¬((0:ℕ)=1) by omega,↓reduceIte,bA,dQ]
exact bP _ (cm _ (aX 3 bn) j it)}}
{
rcases jF with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
{simp[cc,cF,hP,cv,da]}
{
simp only[show (0:ℕ)<1 by omega,show (1:ℕ)-1=0 by omega,show¬((0:ℕ)=1) by omega,↓reduceIte]
rw[cA,cc,cF,cF,hX,hP,cv,cv,eX,eX,e5 p j];abel}
{simp[cc,cF,hX,cv,da]}}}
obtain⟨ff,ee,fX⟩:=ib 2 0 (by omega);obtain⟨e3,et,fI⟩:=ib 1 1 (by omega);obtain⟨fn,ek,fY⟩:=ib 0 2 (by omega)
simp only[show (0:ℕ)<2 by omega,show (0:ℕ)<1 by omega,show¬(0:ℕ)<0 by omega,
show (2:ℕ)-1=1 by omega,show (1:ℕ)-1=0 by omega,↓reduceIte,cB,bA,dQ] at fX fI fY
let ea:=eY-(ff+e3+fn);let dI:=0-(ff+(2:l)•e3+(4:l)•fn);let dX:=0-(ff+(3:l)•e3+(4:l)•fn);let bG:=ff+(3:l)•ea+(2:l)•dI+dX;let b6:=e3+(4:l)•dI+dX;let bC:=fn+(3:l)•ea+(4:l)•dI+(3:l)•dX
have jJ:M ea=0:=by simp only[ea,cA,b2,lX,fX,fI,fY,<-oc,dm,d0,cG,dB,bI];exact nG (G p cC) (G p cw) (G j cC) (G j cw)
have hC:M dI=0:=by{
simp only[dI,cA,b2,bU,a7,cc,dQ,fX,fI,fY,show¬((0:ℕ)=1) by omega,↓reduceIte];rw[eU,nE (G p cC) (G p cw) (G j cC) (G j cw),eU]
have:G fB ez=(G p cC+(2:l)•G p cw)+(2:l)•(G j cC+(2:l)•G j cw):=by rw[<-mv];simp only[fB,d0,cG,dB,eP,cU,bu];abel
rw[<-this,mo]}
have iP:M dX=0:=by{
simp only[dX,cA,b2,bU,a7,cc,dQ,fX,fI,fY,show¬((0:ℕ)=1) by omega,↓reduceIte];rw[eU,nF (G p cC) (G p cw) (G j cC) (G j cw),eU]
have:G fv fr=(G p cC+(3:l)•G p cw)+(3:l)•(G j cC+(3:l)•G j cw):=by rw[<-ly];simp only[fv,d0,cG,dB,eP,cU,bu];abel
rw[<-this,ow]}
have iG:bG∈Y (F 3 x) (n+2) h:=by have h1:ea∈Y (F 3 x) (n+2) h:=bQ _ jb (aE _ (aE _ ee et) ek);have f0:dI∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));have fO:dX∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));exact aE _ (aE _ (aE _ ee (ay _ _ h1)) (ay _ _ f0)) fO
have hH:b6∈Y (F 3 x) (n+2) h:=by have f0:dI∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));have fO:dX∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));exact aE _ (aE _ et (ay _ _ f0)) fO
have hY:bC∈Y (F 3 x) (n+2) h:=by have h1:ea∈Y (F 3 x) (n+2) h:=bQ _ jb (aE _ (aE _ ee et) ek);have f0:dI∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));have fO:dX∈Y (F 3 x) (n+2) h:=bQ _ (ap _) (aE _ (aE _ ee (ay _ _ et)) (ay _ _ ek));exact aE _ (aE _ (aE _ ek (ay _ _ h1)) (ay _ _ f0)) (ay _ _ fO)
have iq:M bG=-G p cC:=by simp[bG,b2,bU,fX,jJ,hC,iP]
have iF:M b6=-G p cw-G j cC:=by simp[b6,b2,bU,fI,hC,iP]
have h6:M bC=-G j cw:=by simp[bC,b2,bU,fY,jJ,hC,iP]
obtain⟨oe,j7,n9⟩:=jc eY 0 0 (ff+e3+fn) (ff+(2:l)•e3+(4:l)•fn) (ff+(3:l)•e3+(4:l)•fn);have ky:bG+b6+bC=eY:=by rw[<-oe];simp only[bG,b6,bC,ea,dI,dX];abel
have nk:bG+(2:l)•b6+(4:l)•bC=0:=by rw[<-j7];simp only[bG,b6,bC,ea,dI,dX,cU];abel
have os:bG+(3:l)•b6+(4:l)•bC=0:=by rw[<-n9];simp only[bG,b6,bC,ea,dI,dX,cU];abel
have gM:∀(rhs:W l (c+1)),rhs∈Y (F 3 x) (n+3) (h+1)->M rhs=0->∃fp∈Y (F 3 x) (n+3) h,M fp=rhs:=ih 3 (by omega) (by omega);obtain⟨eO,gL,gl⟩:=gM (-G p bG) (bP _ (by convert cm _ (aX 3 bn) p iG)) (by simp[cc,cF,iq,cv,da]);obtain⟨eT,g0,gx⟩:=gM (-G p b6-G j bG) (bQ _ (bP _ (by convert cm _ (aX 3 bn) p hH)) (by convert cm _ (aX 3 bn) j iG)) (by rw[cA,cc,cF,cF,iF,iq,gz,cv,cv,da,e5 p j];abel);obtain⟨fq,g6,gn⟩:=gM (-G p bC-G j b6) (bQ _ (bP _ (by convert cm _ (aX 3 bn) p hY)) (by convert cm _ (aX 3 bn) j hH)) (by rw[cA,cc,cF,cF,h6,iF];simp only[gz,cv,da,cB,bA];rw[e5 p j];abel);obtain⟨fc,gF,gJ⟩:=gM (-G j bC) (bP _ (by convert cm _ (aX 3 bn) j hY)) (by simp[cc,cF,h6,cv,da]);let eI:=-(eO+eT+fq+fc);let el:=-(eO+(2:l)•eT+(4:l)•fq+(3:l)•fc);let ej:=-(eO+(3:l)•eT+(4:l)•fq+(2:l)•fc);let b3:=eO+(3:l)•eI+(2:l)•el+ej;let bD:=eT+(4:l)•el+ej;let bE:=fq+(3:l)•eI+(4:l)•el+(3:l)•ej;let cg:=fc
have jK:M eI=0:=by{
simp only[eI,cc,b2,gl,gx,gn,gJ]
have:-G p bG+(-G p b6-G j bG)+(-G p bC-G j b6)+-G j bC=-G dm (bG+b6+bC):=by simp only[dm,d0,cG,dB,bI];abel
rw[this,ky,n3,bA,bA]}
have iN:M el=0:=by{
simp only[el,cc,b2,bU,gl,gx,gn,gJ]
have:-G p bG+(2:l)•(-G p b6-G j bG)+(4:l)•(-G p bC-G j b6)+(3:l)•-G j bC=-G fB (bG+(2:l)•b6+(4:l)•bC):=by rw[nC (G p bG) (G p b6) (G p bC) (G j bG) (G j b6) (G j bC)];simp only[fB,d0,cG,dB,eP,cU,bu];abel
rw[this,nk,bl,bA,bA]}
have hZ:M ej=0:=by{
simp only[ej,cc,b2,bU,gl,gx,gn,gJ]
have:-G p bG+(3:l)•(-G p b6-G j bG)+(4:l)•(-G p bC-G j b6)+(2:l)•-G j bC=-G fv (bG+(3:l)•b6+(4:l)•bC):=by rw[nD (G p bG) (G p b6) (G p bC) (G j bG) (G j b6) (G j bC)];simp only[fv,d0,cG,dB,eP,cU,bu];abel
rw[this,os,bl,bA,bA]}
have ji:eI∈Y (F 3 x) (n+3) h:=bP _ (aE _ (aE _ (aE _ gL g0) g6) gF);have hu:el∈Y (F 3 x) (n+3) h:=bP _ (aE _ (aE _ (aE _ gL (ay _ _ g0)) (ay _ _ g6)) (ay _ _ gF));have hS:ej∈Y (F 3 x) (n+3) h:=bP _ (aE _ (aE _ (aE _ gL (ay _ _ g0)) (ay _ _ g6)) (ay _ _ gF));have h8:b3∈Y (F 3 x) (n+3) h:=aE _ (aE _ (aE _ gL (ay _ _ ji)) (ay _ _ hu)) hS;have iJ:bD∈Y (F 3 x) (n+3) h:=aE _ (aE _ g0 (ay _ _ hu)) hS;have hL:bE∈Y (F 3 x) (n+3) h:=aE _ (aE _ (aE _ g6 (ay _ _ ji)) (ay _ _ hu)) (ay _ _ hS);have hA:cg∈Y (F 3 x) (n+3) h:=gF;have hG:M b3=-G p bG:=by simp[b3,b2,bU,gl,jK,iN,hZ]
have ig:M bD=-G p b6-G j bG:=by simp[bD,b2,bU,gx,iN,hZ]
have ir:M bE=-G p bC-G j b6:=by simp[bE,b2,bU,gn,jK,iN,hZ]
have io:M cg=-G j bC:=gJ;obtain⟨kS,ld,ms⟩:=jc 0 0 0 (eO+eT+fq+fc) (eO+(2:l)•eT+(4:l)•fq+(3:l)•fc) (eO+(3:l)•eT+(4:l)•fq+(2:l)•fc);have kF:b3+bD+bE+cg=0:=by rw[<-kS];simp only[b3,bD,bE,cg,eI,el,ej,dQ];abel
have lh:b3+(2:l)•bD+(4:l)•bE+(3:l)•cg=0:=by rw[<-ld];simp only[b3,bD,bE,cg,eI,el,ej,dQ,cU];abel
have oa:b3+(3:l)•bD+(4:l)•bE+(2:l)•cg=0:=by rw[<-ms];simp only[b3,bD,bE,cg,eI,el,ej,dQ,cU];abel
have gd:∀(rhs:W l (c+1)),rhs∈Y (F 3 x) (n+4) (h+1)->M rhs=0->∃fp∈Y (F 3 x) (n+4) h,M fp=rhs:=ih 4 (by omega) (by omega);obtain⟨fk,ha,gU⟩:=gd (-G p b3) (bP _ (by convert cm _ (aX 3 bn) p h8)) (by simp[cc,cF,hG,cv,da]);obtain⟨e1,g3,gT⟩:=gd (-G p bD-G j b3) (bQ _ (bP _ (by convert cm _ (aX 3 bn) p iJ)) (by convert cm _ (aX 3 bn) j h8)) (by rw[cA,cc,cF,cF,ig,hG,gz,cv,cv,da,e5 p j];abel);obtain⟨eM,hb,gq⟩:=gd (-G p bE-G j bD) (bQ _ (bP _ (by convert cm _ (aX 3 bn) p hL)) (by convert cm _ (aX 3 bn) j iJ)) (by rw[cA,cc,cF,cF,ir,ig,gz,cv,da];simp only[gz,cv,da,cB,bA];rw[e5 p j];abel);obtain⟨fj,gV,gw⟩:=gd (-G p cg-G j bE) (bQ _ (bP _ (by convert cm _ (aX 3 bn) p hA)) (by convert cm _ (aX 3 bn) j hL)) (by rw[cA,cc,cF,cF,io,ir,gz,cv,cv,da,e5 p j];abel);obtain⟨e7,hi,hj⟩:=gd (-G j cg) (bP _ (by convert cm _ (aX 3 bn) j hA)) (by simp[cc,cF,io,cv,da]);let eF:=-(fk+e1+eM+fj+e7);let eo:=-(fk+(2:l)•e1+(4:l)•eM+(3:l)•fj+e7);let en:=-(fk+(3:l)•e1+(4:l)•eM+(2:l)•fj+e7);let cZ:=fk+(3:l)•eF+(2:l)•eo+en;let c2:=e1+(4:l)•eo+en;let c7:=eM+(3:l)•eF+(4:l)•eo+(3:l)•en;let dg:=fj;let dd:=e7
have i3:M eF=0:=by{
simp only[eF,cc,b2,gU,gT,gq,gw,hj]
have:-G p b3+(-G p bD-G j b3)+(-G p bE-G j bD)+(-G p cg-G j bE)+-G j cg=-G dm (b3+bD+bE+cg):=by simp only[dm,d0,cG,dB,bI];abel
rw[this,kF,bl,bA,bA]}
have hy:M eo=0:=by{
simp only[eo,cc,b2,bU,gU,gT,gq,gw,hj]
have:-G p b3+(2:l)•(-G p bD-G j b3)+(4:l)•(-G p bE-G j bD)+(3:l)•(-G p cg-G j bE)+-G j cg=-G fB (b3+(2:l)•bD+(4:l)•bE+(3:l)•cg):=by rw[nA (G p b3) (G p bD) (G p bE) (G p cg) (G j b3) (G j bD) (G j bE) (G j cg)];simp only[fB,d0,cG,dB,eP,cU,bu];abel
rw[this,lh,bl,bA,bA]}
have iz:M en=0:=by{
simp only[en,cc,b2,bU,gU,gT,gq,gw,hj]
have:-G p b3+(3:l)•(-G p bD-G j b3)+(4:l)•(-G p bE-G j bD)+(2:l)•(-G p cg-G j bE)+-G j cg=-G fv (b3+(3:l)•bD+(4:l)•bE+(2:l)•cg):=by rw[nB (G p b3) (G p bD) (G p bE) (G p cg) (G j b3) (G j bD) (G j bE) (G j cg)];simp only[fv,d0,cG,dB,eP,cU,bu];abel
rw[this,oa,bl,bA,bA]}
have i1:eF∈Y (F 3 x) (n+4) h:=bP _ (aE _ (aE _ (aE _ (aE _ ha g3) hb) gV) hi);have hl:eo∈Y (F 3 x) (n+4) h:=bP _ (aE _ (aE _ (aE _ (aE _ ha (ay _ _ g3)) (ay _ _ hb)) (ay _ _ gV)) hi);have hr:en∈Y (F 3 x) (n+4) h:=bP _ (aE _ (aE _ (aE _ (aE _ ha (ay _ _ g3)) (ay _ _ hb)) (ay _ _ gV)) hi);have lL:cZ∈Y (F 3 x) (n+4) h:=aE _ (aE _ (aE _ ha (ay _ _ i1)) (ay _ _ hl)) hr;have kg:c2∈Y (F 3 x) (n+4) h:=aE _ (aE _ g3 (ay _ _ hl)) hr;have mY:c7∈Y (F 3 x) (n+4) h:=aE _ (aE _ (aE _ hb (ay _ _ i1)) (ay _ _ hl)) (ay _ _ hr);have kW:dg∈Y (F 3 x) (n+4) h:=gV;have m6:dd∈Y (F 3 x) (n+4) h:=hi;have mD:M cZ=-G p b3:=by simp[cZ,b2,bU,gU,i3,hy,iz]
have lu:M c2=-G p bD-G j b3:=by simp[c2,b2,bU,gT,hy,iz]
have k2:M c7=-G p bE-G j bD:=by simp[c7,b2,bU,gq,i3,hy,iz]
have k1:M dg=-G p cg-G j bE:=gw;have np:M dd=-G j cg:=hj;obtain⟨nU,nJ,kL⟩:=jc 0 0 0 (fk+e1+eM+fj+e7) (fk+(2:l)•e1+(4:l)•eM+(3:l)•fj+e7) (fk+(3:l)•e1+(4:l)•eM+(2:l)•fj+e7);have jA:cZ+c2+c7+dg+dd=0:=by rw[<-nU];simp only[cZ,c2,c7,dg,dd,eF,eo,en,dQ];abel
have jQ:cZ+(2:l)•c2+(4:l)•c7+(3:l)•dg+dd=0:=by rw[<-nJ];simp only[cZ,c2,c7,dg,dd,eF,eo,en,dQ,cU];abel
have jt:cZ+(3:l)•c2+(4:l)•c7+(2:l)•dg+dd=0:=by rw[<-kL];simp only[cZ,c2,c7,dg,dd,eF,eo,en,dQ,cU];abel
let L:ℕ->ℕ->W l (c+1):=λi k=>
match i,k with
| 0,0=>α
| 1,0=>cC | 0,1=>cw
| 2,0=>bG | 1,1=>b6 | 0,2=>bC
| 3,0=>b3 | 2,1=>bD | 1,2=>bE | 0,3=>cg
| 4,0=>cZ | 3,1=>c2 | 2,2=>c7 | 1,3=>dg | 0,4=>dd
| _,_=>0
refine⟨L,rfl,?_,?_,?_⟩
{
intro i k h5
match i,k with
| 0,0=>simpa[L] using dU
| 1,0=>simpa[L] using hV
| 0,1=>simpa[L] using it
| 2,0=>simpa[L] using iG
| 1,1=>simpa[L] using hH
| 0,2=>simpa[L] using hY
| 3,0=>simpa[L] using h8
| 2,1=>simpa[L] using iJ
| 1,2=>simpa[L] using hL
| 0,3=>simpa[L] using hA
| 4,0=>simpa[L] using lL
| 3,1=>simpa[L] using kg
| 2,2=>simpa[L] using mY
| 1,3=>simpa[L] using kW
| 0,4=>simpa[L] using m6
| _+5,_=>omega | _+4,_+1=>omega | _+3,_+2=>omega | _+2,_+3=>omega | _+1,_+4=>omega | 0,_+5=>omega}
{
intro i k aC oO
match i,k with
| 0,0=>omega
| 1,0=>simpa[L] using hP
| 0,1=>simpa[L] using hX
| 2,0=>simpa[L] using iq
| 1,1=>simpa[L] using iF
| 0,2=>simpa[L] using h6
| 3,0=>simpa[L] using hG
| 2,1=>simpa[L] using ig
| 1,2=>simpa[L] using ir
| 0,3=>simpa[L] using io
| 4,0=>simpa[L] using mD
| 3,1=>simpa[L] using lu
| 2,2=>simpa[L] using k2
| 1,3=>simpa[L] using k1
| 0,4=>simpa[L] using np
| _+5,_=>omega | _+4,_+1=>omega | _+3,_+2=>omega | _+2,_+3=>omega | _+1,_+4=>omega | 0,_+5=>omega}
{
have d3:=ml p j L
simp only[L] at d3 ⊢;rw[d3];have k8:G (p+(1:l)•j) (cZ+c2+c7+dg+dd)=0:=by rw[jA,bl]
have nw:G (p+(2:l)•j) (cZ+(2:l)•c2+(4:l)•c7+(3:l)•dg+dd)=0:=by rw[jQ,bl]
have nj:G (p+(3:l)•j) (cZ+(3:l)•c2+(4:l)•c7+(2:l)•dg+dd)=0:=by rw[jt,bl]
obtain⟨oT,k0,nN,mw,oN,lI,kl,kn,oH,mr,lH,n8⟩:=nc;rw[k0,nN,mw,lI,kl,kn,mr,lH,n8];simp only[bI];rw[show cZ+c2+c7+dg+dd=0 from jA] at k8 ⊢;simp only[bl,cb,aQ];have:G (p+(2:l)•j) (cZ+(2:l)•c2+(4:l)•c7+(3:l)•dg+dd)=0:=nw;have:G (p+(3:l)•j) (cZ+(3:l)•c2+(4:l)•c7+(2:l)•dg+dd)=0:=nj;funext I;simp only[bj,bi,aM,cG,eP,jQ,jt,bl,cb,aW]}}}}
abbrev bC:=Fin 4×Fin 4×Fin 4
abbrev cP (r:ℕ):=bC->W (ZMod 5) r
def aT (c:bC):ℕ:=c.1.val+c.2.1.val+c.2.2.val
def cd {r:ℕ} (f:cP r) (c:bC):W l r:=if d:0<c.1.val then f (⟨c.1.val-1,by omega⟩,c.2.1,c.2.2) else 0
def a6 {r:ℕ} (f:cP r) (c:bC):W l r:=if d:0<c.2.1.val then f (c.1,⟨c.2.1.val-1,by omega⟩,c.2.2) else 0
def a8 {r:ℕ} (f:cP r) (c:bC):W l r:=if d:0<c.2.2.val then f (c.1,c.2.1,⟨c.2.2.val-1,by omega⟩) else 0
def dI {r:ℕ} (f:cP r):cP r:=cd f+a6 f+a8 f
def fu (d:bC->l) (c:bC):l:=(if e:0<c.1.val then d (⟨c.1.val-1,by omega⟩,c.2.1,c.2.2) else 0)+(if e:0<c.2.1.val then d (c.1,⟨c.2.1.val-1,by omega⟩,c.2.2) else 0)+(if e:0<c.2.2.val then d (c.1,c.2.1,⟨c.2.2.val-1,by omega⟩) else 0)
def jw:(bC->l)→ₗ[l] (bC->l) where
 toFun:=fu
 map_add' a b:=by funext k;simp only[fu,bj];split_ifs<;>ring
 map_smul' r a:=by funext k;simp only[fu,bi,du,RingHom.id_apply];split_ifs<;>ring
def Q4:bC->l
 | (0,1,3)=>4 | (0,3,1)=>1
 | (1,0,3)=>3 | (1,1,2)=>3 | (1,2,1)=>2 | (1,3,0)=>2
 | (2,0,2)=>2 | (2,2,0)=>3
 | (3,0,1)=>3 | (3,1,0)=>2
 | _=>0
lemma nH:∀c:bC,fu Q4 c=if c=(0,3,2) then 1 else if c=(0,2,3) then 4 else 0:=by decide
lemma ik:∀c:bC,Q4 c≠0->aT c=4:=by decide
def a4 {r:ℕ} (p d:u l r) (f:cP r) (c:bC):W l r:=M (f c)+G p (a6 f c)+G d (a8 f c)
lemma mW {r:ℕ} (f:cP r):cd (a6 f)=a6 (cd f):=by funext ⟨e,s,t⟩;simp only[cd,a6];split_ifs<;>rfl
lemma mX {r:ℕ} (f:cP r):cd (a8 f)=a8 (cd f):=by funext ⟨e,s,t⟩;simp only[cd,a8];split_ifs<;>rfl
lemma jd {r:ℕ} (f:cP r):a6 (a8 f)=a8 (a6 f):=by funext ⟨e,s,t⟩;simp only[a6,a8];split_ifs<;>rfl
lemma nd {r:ℕ} (p d:u l r) (f:cP r):cd (a4 p d f)=a4 p d (cd f):=by{
funext ⟨e,s,t⟩
by_cases c:0<e.val
{
have j:a6 (cd f) (e,s,t)=cd (a6 f) (e,s,t):=by rw[mW]
have k:a8 (cd f) (e,s,t)=cd (a8 f) (e,s,t):=by rw[mX]
simp only[a4,j,k,cd,c,↓reduceDIte]}
{
simp only[cd,a4,c,↓reduceDIte,a6,a8]
by_cases h:0<s.val<;>by_cases i:0<t.val<;>
 simp only[h,i,↓reduceDIte,a7,bl,aW]}}
lemma kT {r:ℕ} (p d:u l r) (f:cP r):a6 (a4 p d f)=a4 p d (a6 f):=by{
funext ⟨e,s,t⟩
by_cases c:0<s.val
{
have k:a6 (a6 f) (e,s,t)=(if j:0<s.val then a6 f (e,⟨s.val-1,by omega⟩,t) else 0):=rfl;have h:a8 (a6 f) (e,s,t)=a6 (a8 f) (e,s,t):=by rw[jd]
simp only[a4,h,a6,c,↓reduceDIte]}
{
simp only[a6,a4,c,↓reduceDIte,a8]
by_cases i:0<t.val<;>
 simp only[i,↓reduceDIte,a7,bl,aW]}}
lemma kU {r:ℕ} (p d:u l r) (f:cP r):a8 (a4 p d f)=a4 p d (a8 f):=by{
funext ⟨e,s,t⟩
by_cases c:0<t.val
{
have h:a6 (a8 f) (e,s,t)=a8 (a6 f) (e,s,t):=by rw[jd]
simp only[a4,h,a8,c,↓reduceDIte]}
{
simp only[a8,a4,c,↓reduceDIte,a6]
by_cases i:0<s.val<;>
 simp only[i,↓reduceDIte,a7,bl,aW]}}
lemma nf {r:ℕ} (p h:u l r) (f:cP r):dI (a4 p h f)=a4 p h (dI f):=by{
have i:∀c d:cP r,a4 p h (c+d)=a4 p h c+a4 p h d:=λc d=>by{
funext ⟨e,s,t⟩;simp only[a4,bj,b2,a6,a8]
by_cases n:0<s.val<;>by_cases j:0<t.val<;>
 simp only[n,j,↓reduceDIte,cG,bl,aW]<;>abel}
have y:∀c d:cP r,cd (c+d)=cd c+cd d:=λc d=>by funext k;simp only[cd,bj];split_ifs<;>simp only[aW]
have o:∀c d:cP r,a6 (c+d)=a6 c+a6 d:=λc d=>by funext k;simp only[a6,bj];split_ifs<;>simp only[aW]
have x:∀c d:cP r,a8 (c+d)=a8 c+a8 d:=λc d=>by funext k;simp only[a8,bj];split_ifs<;>simp only[aW]
change cd (a4 p h f)+a6 (a4 p h f)+a8 (a4 p h f)=a4 p h (cd f+a6 f+a8 f);rw[nd,kT,kU,i,i]}
lemma je {r:ℕ} (p c:u l r) (f:cP r):a4 p c (a4 p c f)=0:=by{funext k;simp only[a4,aM,b2,d4,cF,aQ];have e:a6 (a4 p c f) k=a4 p c (a6 f) k:=ao (kT p c f) k;have d:a8 (a4 p c f) k=a4 p c (a8 f) k:=ao (kU p c f) k;rw[e,d];simp only[a4,cG,da,aW,aQ];have h:a6 (a8 f) k=a8 (a6 f) k:=ao (jd f) k;rw[h,e5 p c];abel}
def fi {r:ℕ} (p i:u l r) (a b:cP r):W l (r+1):=
 let d:u l (r+1):=Z (o r) 1;let e:u l (r+1):=d+A r p;let h:u l (r+1):=d+A r i
 ∑c:bC,O (C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V d^(3-c.1.val)*V e^(3-c.2.1.val)*V h^(3-c.2.2.val)) (N (o r) (P (a c))+P (b c))
set_option maxHeartbeats 800000 in
lemma ng {r:ℕ} (p Q:u l r) (a b:cP r):M (fi p Q a b)=fi p Q (dI b-a4 p Q a) (a4 p Q b):=by{
let k:u l (r+1):=Z (o r) 1;let n:u l (r+1):=k+A r p;let x:u l (r+1):=k+A r Q
let i (d:bC):ac (Fin (r+1)) l:=
 C (aU d.1.val*aU d.2.1.val*aU d.2.2.val)*V k^(3-d.1.val)*V n^(3-d.2.1.val)*V x^(3-d.2.2.val)
have aI:∀(v:u l (r+1)) (E:ℕ) (h:Fin (r+1)),aA h (V v^E)=if E=0 then 0 else C (E:l)*C (v h)*V v^(E-1):=by{
intro v E h;induction E with
| zero=>simp
| succ E a0=>{
rw[dH,eW,a0,hd]
by_cases aF:E=0
{subst aF;simp}
{
simp only[aF,↓reduceIte,i0,show 1+E≠0 by omega,map_natCast,bV]
rw[bk (↑E*C (v h)),<-dH,show E-1+1=E by omega];push_cast;ring}}}
have aY:∀(d:bC) (y:W l (r+1)),(∑h:Fin (r+1),N h (O (aA h (i d)) y))=(if e:d.1.val+1<4 then O (i (⟨d.1.val+1,e⟩,d.2.1,d.2.2)) (G k y) else 0)+(if e:d.2.1.val+1<4 then O (i (d.1,⟨d.2.1.val+1,e⟩,d.2.2)) (G n y) else 0)+(if e:d.2.2.val+1<4 then O (i (d.1,d.2.1,⟨d.2.2.val+1,e⟩)) (G x y) else 0):=by{
intro⟨c,s,t⟩ y
have aT:∀h:Fin (r+1),aA h (i (c,s,t))=(if e:c.val+1<4 then C (k h)*i (⟨c.val+1,e⟩,s,t) else 0)+(if e:s.val+1<4 then C (n h)*i (c,⟨s.val+1,e⟩,t) else 0)+(if e:t.val+1<4 then C (x h)*i (c,s,⟨t.val+1,e⟩) else 0):=by{
intro h;simp only[i,eW,hs,cq,aQ,aI]
have bg:C (aU c.val)*(if 3-c.val=0 then 0 else C ((3-c.val:ℕ):l)*C (k h)*V k^(3-c.val-1))=if e:c.val+1<4 then C (k h)*C (aU (c.val+1))*V k^(3-(c.val+1)) else 0:=by{
split_ifs with ak S S
{have:=c.isLt;omega}
{
have ab:c.val=3:=by omega
simp[ab,aU]}
{
have Y:=jr c.val;rw[show 3-c.val-1=3-(c.val+1) by omega]
calc C (aU c.val)*(C ((3-c.val:ℕ):l)*C (k h)*V k^(3-(c.val+1)))
_=C (k h)*C (aU c.val*((3-c.val:ℕ):l))*V k^(3-(c.val+1)):=by rw[aL];ring
_=_:=by rw[Y]}
{exfalso;have:=c.isLt;omega}}
have a5:C (aU s.val)*(if 3-s.val=0 then 0 else C ((3-s.val:ℕ):l)*C (n h)*V n^(3-s.val-1))=if e:s.val+1<4 then C (n h)*C (aU (s.val+1))*V n^(3-(s.val+1)) else 0:=by{
split_ifs with ak S S
{have:=s.isLt;omega}
{
have ab:s.val=3:=by omega
simp[ab,aU]}
{
have Y:=jr s.val;rw[show 3-s.val-1=3-(s.val+1) by omega]
calc C (aU s.val)*(C ((3-s.val:ℕ):l)*C (n h)*V n^(3-(s.val+1)))
_=C (n h)*C (aU s.val*((3-s.val:ℕ):l))*V n^(3-(s.val+1)):=by rw[aL];ring
_=_:=by rw[Y]}
{exfalso;have:=s.isLt;omega}}
have aX:C (aU t.val)*(if 3-t.val=0 then 0 else C ((3-t.val:ℕ):l)*C (x h)*V x^(3-t.val-1))=if e:t.val+1<4 then C (x h)*C (aU (t.val+1))*V x^(3-(t.val+1)) else 0:=by{
split_ifs with ak S S
{have:=t.isLt;omega}
{
have ab:t.val=3:=by omega
simp[ab,aU]}
{
have Y:=jr t.val;rw[show 3-t.val-1=3-(t.val+1) by omega]
calc C (aU t.val)*(C ((3-t.val:ℕ):l)*C (x h)*V x^(3-(t.val+1)))
_=C (x h)*C (aU t.val*((3-t.val:ℕ):l))*V x^(3-(t.val+1)):=by rw[aL];ring
_=_:=by rw[Y]}
{exfalso;have:=t.isLt;omega}}
have bp:C (aU c.val)*(if 3-c.val=0 then 0 else C ((3-c.val:ℕ):l)*C (k h)*V k^(3-c.val-1))*(C (aU s.val)*V n^(3-s.val))*(C (aU t.val)*V x^(3-t.val))=if e:c.val+1<4 then C (k h)*i (⟨c.val+1,e⟩,s,t) else 0:=by rw[bg];by_cases e:c.val+1<4<;>simp only[e,↓reduceDIte,i,aL,cq]<;>ring
have bm:(C (aU c.val)*V k^(3-c.val))*(C (aU s.val)*(if 3-s.val=0 then 0 else C ((3-s.val:ℕ):l)*C (n h)*V n^(3-s.val-1)))*(C (aU t.val)*V x^(3-t.val))=if e:s.val+1<4 then C (n h)*i (c,⟨s.val+1,e⟩,t) else 0:=by rw[a5];by_cases e:s.val+1<4<;>simp only[e,↓reduceDIte,i,aL,cq,ag]<;>ring
have bd:(C (aU c.val)*V k^(3-c.val))*(C (aU s.val)*V n^(3-s.val))*(C (aU t.val)*(if 3-t.val=0 then 0 else C ((3-t.val:ℕ):l)*C (x h)*V x^(3-t.val-1)))=if e:t.val+1<4 then C (x h)*i (c,s,⟨t.val+1,e⟩) else 0:=by rw[aX];by_cases e:t.val+1<4<;>simp only[e,↓reduceDIte,i,aL,ag]<;>ring
rw[<-bp,<-bm,<-bd];simp only[aL];ring}
have T:∀(U:Prop) [Decidable U] (v:u l (r+1)) (H:ac (Fin (r+1)) l),(∑h:Fin (r+1),N h (O (if U then C (v h)*H else 0) y))=if U then O H (G v y) else 0:=by{
intro U _ v H;by_cases aC:U
{
simp only[aC,↓reduceIte];funext I
simp only[aJ,N,O,G,bt];refine aH rfl λh _=>?_;split_ifs<;>ring}
{simp only[aC,↓reduceIte];funext I;simp only[aJ,N,O,cq,ag,ite_self,g2,aM]}}
have aK:∀(H au:ac (Fin (r+1)) l),O (H+au) y=O H y+O au y:=λH au=>by funext I;simp only[O,bj,gh]
simp_rw [aT,aK,eJ,c6]
have aR:(∑h:Fin (r+1),N h (O (if e:c.val+1<4 then C (k h)*i (⟨c.val+1,e⟩,s,t) else 0) y))=if e:c.val+1<4 then O (i (⟨c.val+1,e⟩,s,t)) (G k y) else 0:=by{
by_cases e:c.val+1<4
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T True k (i (⟨c.val+1,e⟩,s,t))}
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T False k 0}}
have aV:(∑h:Fin (r+1),N h (O (if e:s.val+1<4 then C (n h)*i (c,⟨s.val+1,e⟩,t) else 0) y))=if e:s.val+1<4 then O (i (c,⟨s.val+1,e⟩,t)) (G n y) else 0:=by{
by_cases e:s.val+1<4
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T True n (i (c,⟨s.val+1,e⟩,t))}
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T False n 0}}
have ba:(∑h:Fin (r+1),N h (O (if e:t.val+1<4 then C (x h)*i (c,s,⟨t.val+1,e⟩) else 0) y))=if e:t.val+1<4 then O (i (c,s,⟨t.val+1,e⟩)) (G x y) else 0:=by{
by_cases e:t.val+1<4
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T True x (i (c,s,⟨t.val+1,e⟩))}
{
simp only[e,↓reduceDIte]
simpa only[↓reduceIte] using T False x 0}}
rw[aR,aV,ba]}
have ay:∀(ax:Fin 4->W l (r+1)) (H:Fin 4->ac (Fin (r+1)) l),(∑c:Fin 4,if e:c.val+1<4 then O (H ⟨c.val+1,e⟩) (ax c) else 0)=∑c:Fin 4,O (H c) (if e:0<c.val then ax ⟨c.val-1,by omega⟩ else 0):=by{
intro ax H;funext I;simp only[aJ,Fin.sum_univ_four,O]
simp only[Fin.isValue,hq,Fin.val_one,Fin.val_two,show ((3:Fin 4):ℕ)=3 from rfl,show (0+1<4) from by decide,show (1+1<4) from by decide,show (2+1<4) from by decide,
 show¬(3+1<4) from by decide,show¬(0<0) from by decide,
 show (0<1) from by decide,show (0<2) from by decide,show (0<3) from by decide,
 ↓reduceDIte,aM,ag,aW,aQ]
rfl}
have a1:∀z:bC->W l (r+1),(∑d:bC,if e:d.1.val+1<4 then O (i (⟨d.1.val+1,e⟩,d.2.1,d.2.2)) (z d) else 0)=∑d:bC,O (i d) (if e:0<d.1.val then z (⟨d.1.val-1,by omega⟩,d.2.1,d.2.2) else 0):=by{
intro z;simp_rw [j9];rw[dM];conv_rhs=>rw[dM]
refine aH rfl λs _=>?_;rw[dM];conv_rhs=>rw[dM]
refine aH rfl λt _=>?_;exact ay (λc=>z (c,s,t)) (λc=>i (c,s,t))}
have bi:∀z:bC->W l (r+1),(∑d:bC,if e:d.2.1.val+1<4 then O (i (d.1,⟨d.2.1.val+1,e⟩,d.2.2)) (z d) else 0)=∑d:bC,O (i d) (if e:0<d.2.1.val then z (d.1,⟨d.2.1.val-1,by omega⟩,d.2.2) else 0):=by{
intro z;simp_rw [j9];refine aH rfl λc _=>?_;rw[dM];conv_rhs=>rw[dM]
refine aH rfl λt _=>?_;exact ay (λs=>z (c,s,t)) (λs=>i (c,s,t))}
have be:∀z:bC->W l (r+1),(∑d:bC,if e:d.2.2.val+1<4 then O (i (d.1,d.2.1,⟨d.2.2.val+1,e⟩)) (z d) else 0)=∑d:bC,O (i d) (if e:0<d.2.2.val then z (d.1,d.2.1,⟨d.2.2.val-1,by omega⟩) else 0):=by intro z;simp_rw [j9];refine aH rfl λc _=>aH rfl λs _=>?_;exact ay (λt=>z (c,s,t)) (λt=>i (c,s,t))
have az:∀(v:u l r) (F:W l r),G (A r v) (P F)=P (G v F):=λv F=>by{
funext I;have bf:∀j:Fin r,A r v j.castSucc=v j:=λj=>by simp[A]
have bn:A r v (o r)=0:=by simp[A]
simp only[G,aJ,bO,bn,bf,bH,cq,aW,P]
by_cases ap:o r∈I
{
simp only[ap,↓reduceIte,bH]
exact bo λj _=>by{
simp only[N];split_ifs with aq
{
have ao:o r∈I.erase j.castSucc:=a2.mpr ⟨(aO j).symm,ap⟩
simp only[P,ao,↓reduceIte,ag]}
{rw[ag]}}}
{
simp only[ap,↓reduceIte]
let D:an (Fin r):=af.filter λh:Fin r=>h.castSucc∈I
rw[bN];refine aH rfl λj _=>by{
simp only[N];by_cases ai:j∈D
{
have aq:j.castSucc∈I:=(ad.mp ai).2
have ao:o r ∉ I.erase j.castSucc:=λar=>ap (dV ar)
have aS:af.filter (λh:Fin r=>h.castSucc∈I.erase j.castSucc)=D.erase j:=by ext d;simp[D,a2,b9]
have bh:(I.erase j.castSucc).filter (λw=>w<j.castSucc)=((D.erase j).filter (λw=>w<j)).map am:=by{
ext m;refine av (by simp[a2,ao,aO]) (λd=>by simp[D,ad,a2,bX,dK,
 b9,Fin.castSucc_lt_castSucc_iff]) m}
simp only[aq,ao,↓reduceIte,P,ah,bh,dh,aS];change C (v j)*(C ((-1:l)^((D.erase j).filter λw=>w<j).card)*a3 aP (F (D.erase j)))=a3 aP (C (v j)*(if j∈D then C ((-1:l)^((D.erase j).filter λw=>w<j).card)*F (D.erase j) else 0));rw[aw ai];simp only[aL,de,dS,bV,eN]}
{
have aq:j.castSucc ∉ I:=λar=>ai (ad.mpr ⟨aB _,ar⟩)
simp only[aq,↓reduceIte,ag];change 0=a3 aP (C (v j)*(if j∈D then C (ah l j (D.erase j))*F (D.erase j) else 0));rw[al ai,ag,bH]}}}}
have aD:∀F:W l (r+1),G k F=N (o r) F:=λF=>
 (ev (o r) F).symm
have aZ:M (fi p Q a b)=∑d:bC,M (O (i d) (N (o r) (P (a d))+P (b d))):=by{
funext I;simp only[fi,M,aJ,N,bN]
rw[dM];refine aH rfl λh _=>by{
by_cases aE:h∈I
{simp only[aE,↓reduceIte];rw[bt]}
{simp only[aE,↓reduceIte,g2]}}}
rw[aZ];simp_rw [fJ,aY,b2,f8,e8,c6];simp_rw [a1,bi,be];rw[fi];simp_rw [<-c6];refine aH rfl λd _=>?_
have ak:∀(L J:W l r),G k (N (o r) (P L)+P J)=N (o r) (P J):=λL J=>by rw[aD,eJ,gK,aQ]
have S:∀(v:u l r) (L J:W l r),G (k+A r v) (N (o r) (P L)+P J)=N (o r) (P J-P (G v L))+P (G v J):=λv L J=>by rw[d0,aD,eJ,gK,aQ,cG,ev (o r) (P L),e5 (A r v) (Z (o r) 1) (P L),<-ev,az,az];funext I;simp only[N,bj,cM,cz,fh];split_ifs<;>ring
have a9:n=k+A r p:=rfl;have aN:x=k+A r Q:=rfl;simp only[a9,aN,ak,S,cM,a4,dI,cd,a6,a8,bj];funext I;simp only[O,bj,cM,cz,aM]
by_cases aG:0<d.1.val<;>by_cases bc:0<d.2.1.val<;>by_cases a7:0<d.2.2.val<;>
 simp only[aG,bc,a7,↓reduceDIte,N,P,bY,fh,dS,bH,bl,ag,aW,aQ,cB,bA,bj,cM,cz,aM]<;>
 split_ifs<;>ring}
set_option maxHeartbeats 1600000 in
lemma nh {r i e:ℕ} [cV (cH 5)] (x:ae (u l r)) (b1:∀bG∈x,bG≠0) (ev:c4 x) (gI:2*5*e=2*i+5*ak x) (eM:∀(E0:ae (u l r)),(∀bG∈E0,bG≠0)->∀bH eU,HasCohom (F 3 E0) bH eU->2*5*eU<=2*bH+5*ak E0) (p y:u l r) (gv:p ∉ aZ x\/y ∉ aZ x)
 {α:W l r} (gy:α∈Y (F 3 x) i e) (f3:M α=0) (fN:jq x i e p y α):
 let n:u l (r+1):=Z (o r) 1;let Q:u l (r+1):=n+A r p;let T:u l (r+1):=n+A r y;let a2:=n::Q::T::x.map (A r)
 ∃b6∈Y (n::F 3 a2) (i+10) (e+1),M b6=0/\aC 9 b6=0/\ai 9 b6=α/\(∀d:aj l (u l (r+1)),U l d+1=r+1->d≠D l r->∀I,aq d ((i+10)-(e+1)+1-z (F 3 a2) d) (b6 I)):=by{
intro n Q T a2;obtain⟨dc,e2,ek,fh,e9⟩:=fN;let cl:W l r:=G p (dc 2 2)+G y (dc 3 1);let eQ:W l r:=G p (dc 1 3)+G y (dc 2 2);have fk:eQ=-cl:=gZ e9;have fC:cl∈Y (F 3 x) (i+5) (e+1):=aE _ (by convert cm _ (aX 3 b1) p (ek 2 2 (by omega)) using 2) (by convert cm _ (aX 3 b1) y (ek 3 1 (by omega)) using 2);let bn:cP r:=λc=>if c.1.val=0/\c.2.1.val+c.2.2.val<=4 then dc c.2.1.val c.2.2.val else 0
have fn:a4 p y bn=λc=>if c=(0,3,2) then cl else if c=(0,2,3) then -cl else 0:=by{
funext ⟨bY,s,t⟩
by_cases eN:bY.val=0
{
have br:bY=0:=Fin.ext eN;subst br
by_cases cW:s.val+t.val<=4
{
by_cases bg:s.val+t.val=0
{
have bm:s=0:=Fin.ext (by omega);have E:t=0:=Fin.ext (by omega);subst bm;subst E
simp[a4,bn,e2,f3,a6,a8,bl]}
{
have dT:=fh s.val t.val (by omega) cW
simp only[a4,bn,hq,dl,cW,↓reduceIte,dT,a6,a8]
have gi:((0:Fin 4),s,t)≠(0,3,2):=λh=>by simp only[Prod.mk.injEq,nZ] at h;have:s.val=3/\t.val=2:=⟨h.2.1,h.2.2⟩;omega
have fE:((0:Fin 4),s,t)≠(0,2,3):=λh=>by simp only[Prod.mk.injEq,nZ] at h;have:s.val=2/\t.val=3:=⟨h.2.1,h.2.2⟩;omega
simp only[gi,fE,↓reduceIte]
by_cases gq:0<s.val<;>by_cases fX:0<t.val<;>
 simp only[gq,fX,↓reduceDIte,dl,hq,show s.val-1+t.val<=4 by omega,show s.val+(t.val-1)<=4 by omega,
 ↓reduceIte,bl,aW]<;>abel}}
{
by_cases e1:s=3/\t=2
{
rcases e1 with⟨rfl,rfl⟩
simp[a4,bn,a6,a8,cl,show (3:Fin 4).val=3 by decide,
 show (2:Fin 4).val=2 by decide,show (1:Fin 4).val=1 by decide,a7]}
{
by_cases eJ:s=2/\t=3
{
rcases eJ with⟨rfl,rfl⟩
simp[a4,bn,a6,a8,<-fk,eQ,show (3:Fin 4).val=3 by decide,
 show (2:Fin 4).val=2 by decide,show (1:Fin 4).val=1 by decide,a7]}
{
have:s.val=3/\t.val=3:=by{
by_contra eO;have:=s.isLt;have:=t.isLt
by_cases ez:s.val=3
{
have ff:t.val=2:=by omega
exact e1 ⟨Fin.ext ez,Fin.ext ff⟩}
{
have fF:s.val=2:=by omega
have d8:t.val=3:=by omega
exact eJ ⟨Fin.ext fF,Fin.ext d8⟩}}
rcases this with⟨ez,d8⟩
have bm:s=3:=Fin.ext ez;have E:t=3:=Fin.ext d8;subst bm;subst E;simp[a4,bn,a6,a8,a7,bl,show (3:Fin 4).val=3 by decide]}}}}
{
have eb:bY≠0:=λh=>eN (by simp[h])
simp[a4,bn,eb,a6,a8,a7,bl,show (bY,s,t)≠(0,3,2) from λh=>eb (by simp only[Prod.mk.injEq] at h;exact h.1),show (bY,s,t)≠(0,2,3) from λh=>eb (by simp only[Prod.mk.injEq] at h;exact h.1)]}}
let bM:cP r:=λc=>Q4 c•cl
have gl:dI bM=a4 p y bn:=by{
rw[fn];funext c;have ab:=nH c
have ax:dI bM c=fu Q4 c•cl:=by simp only[dI,cd,a6,a8,bM,fu,bj];split_ifs<;>simp[dw]
have fe:(4:l)•cl=-cl:=by rw[show (4:l)=-1 from rfl,neg_one_smul]
rw[ax,ab];split_ifs<;>simp[fe]}
have fP:∀m:ℕ,4<=m->m<=9->∃b:cP r,(∀c,aT c<4->b c=0)/\dI b=a4 p y bn/\(∀c,aT c< m->a4 p y b c=0)/\(∀c,b c∈Y (F 3 x) (i+1+aT c) (e+1)):=by{
intro m gG gH;induction m with
| zero=>omega
| succ bv e7=>{
by_cases gz:bv=3
{
subst gz
refine⟨bM,λc aK=>by simp[bM,show Q4 c=0 by by_contra h;have:=ik c h;omega],
 gl,λc aK=>by{
have bg:Q4 c=0:=by by_contra h;have:=ik c h;omega
have ab:∀cL,aT cL<3->Q4 cL=0:=λcL gC=>by by_contra h;have:=ik cL h;omega
have b9:a6 bM c=0:=by{
simp only[a6,bM];split_ifs with bm
{rw[ab _ (by simp only[aT] at aK ⊢;omega),dd]}
{rfl}}
have cc:a8 bM c=0:=by{
simp only[a8,bM];split_ifs with E
{rw[ab _ (by simp only[aT] at aK ⊢;omega),dd]}
{rfl}}
simp only[a4,bM,bg,dd,a7,b9,cc,bl,aW]},
 λc=>by{
by_cases eP:Q4 c=0
{simp[bM,eP]}
{
have:=ik c eP;rw[show i+1+aT c=i+5 by omega]
exact ay _ _ fC}}⟩}
{
obtain⟨b,dB,dF,cN,b8⟩:=e7 (by omega) (by omega)
let L:cP r:=λc=>if aT c=bv then a4 p y b c else 0
have gf:∀c,L c∈Y (F 3 x) (i+1+bv) (e+2):=λc=>by{
simp only[L];split_ifs with aK
{
simp only[a4]
refine aE _ (aE _ ?_ ?_) ?_
{have:=c0 (b8 c);rwa[aK] at this}
{
simp only[a6];split_ifs with bm
{
have j:=cm _ (aX 3 b1) p (b8 (c.1,⟨c.2.1.val-1,by omega⟩,c.2.2))
rwa[show i+1+aT (c.1,⟨c.2.1.val-1,by omega⟩,c.2.2)+1=i+1+bv by simp only[aT] at aK ⊢;omega] at j}
{rw[bl];exact ap _}}
{
simp only[a8];split_ifs with E
{
have j:=cm _ (aX 3 b1) y (b8 (c.1,c.2.1,⟨c.2.2.val-1,by omega⟩))
rwa[show i+1+aT (c.1,c.2.1,⟨c.2.2.val-1,by omega⟩)+1=i+1+bv by simp only[aT] at aK ⊢;omega] at j}
{rw[bl];exact ap _}}}
{exact ap _}}
have gj:∀c,M (L c)=0:=λc=>by{
simp only[L];split_ifs with aK
{
have bg:M (a4 p y b c)+G p (a6 (a4 p y b) c)+G y (a8 (a4 p y b) c)=0:=ao (je p y b) c
have b9:a6 (a4 p y b) c=0:=by simp only[a6];split_ifs with bm;exact cN _ (by simp[aT] at aK ⊢;omega);rfl
have cc:a8 (a4 p y b) c=0:=by simp only[a8];split_ifs with E;exact cN _ (by simp[aT] at aK ⊢;omega);rfl
simpa[b9,cc,bl] using bg}
{exact a7}}
have fz:dI L=0:=by{
funext c
by_cases aK:aT c=bv+1
{
have bg:dI (a4 p y b) c=0:=by{rw[nf,dF,je];rfl}
have cp:cd L c=cd (a4 p y b) c:=by{
simp only[cd,L];split_ifs with ab ax
{rfl}
{exfalso;apply ax;simp only[aT] at aK ⊢;omega}
{rfl}}
have bm:a6 L c=a6 (a4 p y b) c:=by{
simp only[a6,L];split_ifs with ab ax
{rfl}
{exfalso;apply ax;simp only[aT] at aK ⊢;omega}
{rfl}}
have E:a8 L c=a8 (a4 p y b) c:=by{
simp only[a8,L];split_ifs with ab ax
{rfl}
{exfalso;apply ax;simp only[aT] at aK ⊢;omega}
{rfl}}
change cd L c+a6 L c+a8 L c=0;rw[cp,bm,E];exact bg}
{
have cp:cd L c=0:=by{
simp only[cd,L];split_ifs with ab ax
{exfalso;apply aK;simp only[aT] at ax ⊢;omega}
{rfl}
{rfl}}
have bm:a6 L c=0:=by{
simp only[a6,L];split_ifs with ab ax
{exfalso;apply aK;simp only[aT] at ax ⊢;omega}
{rfl}
{rfl}}
have E:a8 L c=0:=by{
simp only[a8,L];split_ifs with ab ax
{exfalso;apply aK;simp only[aT] at ax ⊢;omega}
{rfl}
{rfl}}
change cd L c+a6 L c+a8 L c=0;rw[cp,bm,E,aW,aW]}}
let fD:aj l (bC->l):=
{
carrier:={c8 |∀c,aT c≠bv->c8 c=0}
add_mem':=λab ax c aK=>by simp[ab c aK,ax c aK]
zero_mem':=λ_ _=>rfl
smul_mem':=λr _ h c aK=>by simp[h c aK]}
let cU:aj l (bC->l):=cg jw ⊓ fD;obtain⟨fr,eW⟩:=g1 cU
let π:(bC->l)→ₗ[l] cU:=
 Submodule.linearProjOfIsCompl cU fr eW
let aA:=h5 l cU;let cx:=λt=>∑c:bC,(aA.repr (π (Z c 1)) t)•L c
have fg:∀t,cx t∈Y (F 3 x) (i+1+bv) (e+2):=λt=>
 bq _ λc _=>ay _ _ (gf c)
have gr:∀t,M (cx t)=0:=λt=>by{
have:∀bw:an bC,M (∑c∈bw,(aA.repr (π (Z c 1)) t)•L c)=0:=λbw=>by{
induction bw using b3 with
| empty=>simp[a7]
| insert a bw ct eA=>rw[ce ct,b2,bU,gj a,cb,aQ,eA]}
exact this af}
have f2:∀t,∃dj∈Y (F 3 x) (i+1+bv) (e+1),M dj=cx t:=λt=>by{
have eS:aS (F 3 x) (i+1+bv) (e+2) (cx t):=by by_contra d1;have:=eM x b1 (i+1+bv) (e+2) ⟨cx t,fg t,gr t,d1⟩;omega
simp only[aS,show e+2≠0 by omega,↓reduceIte] at eS;exact eS}
choose dj hρm hρd using f2
let bt:cP r:=λc=>∑t,(aA t).1 c•dj t
have gu:dI bt=0:=by{
funext c;have f5:dI bt c=∑t,fu (aA t).1 c•dj t:=by simp only[dI,cd,a6,a8,bt,fu,bj];split_ifs<;>simp[c6,dw]
rw[f5];exact bo λt _=>by have:=ao (fo.mp (aA t).2.1) c;simp[jw] at this;rw[this,dd]}
have gn:∀c,M (bt c)=L c:=λc=>by{
have ab:M (bt c)=∑t,(aA t).1 c•cx t:=by{
have:∀(bw:an _),M (∑t∈bw,(aA t).1 c•dj t)=∑t∈bw,(aA t).1 c•cx t:=λbw=>by{
induction bw using b3 with
| empty=>simp[a7]
| insert a bw ct eA=>rw[ce ct,ce ct,b2,bU,hρd a,eA]}
exact this af}
rw[ab];funext I;apply MvPolynomial.ext;intro aV
have gp:∀(c8:l) (f:W l r),coeff aV ((c8•f) I)=c8*coeff aV (f I):=λc8 f=>by simp only[bi,bs,<-ds,c7]
have gh:∀(bw:an bC) (cK:bC->W l r),coeff aV ((∑H∈bw,cK H) I)=∑H∈bw,coeff aV (cK H I):=λbw cK=>by simp only[aJ,fQ]
simp only[cx,aJ,fQ,gp,gh];let v:bC->l:=λH=>coeff aV (L H I)
have cX:v∈cU:=by{
refine⟨by{
funext H;simp only[mP,AddHom.coe_mk,jw,fu,aM,v];have bg:=au (λf:W l r=>coeff aV (f I)) (ao fz H);simp only[dI,cd,a6,a8,bj,aM,coeff_add,eL] at bg;convert bg using 1;split_ifs<;>simp},
λH fI=>by simp[v,L,fI]⟩}
have fv:v=∑H:bC,v H•Z H 1:=by funext H;simp[dr]
have fG:π v=⟨v,cX⟩:=Submodule.linearProjOfIsCompl_apply_left eW ⟨v,cX⟩
have gk:aA.repr (π (∑H:bC,v H•Z H 1))=∑H:bC,v H•aA.repr (π (Z H 1)):=by let er:=aA.repr.toLinearMap.comp π;change er (∑H:bC,v H•Z H 1)=∑H:bC,v H•er (Z H 1);rw[bN];exact aH rfl λH _=>c5 er _ _
have fL:∀t,∑H:bC,aA.repr (π (Z H 1)) t*v H=aA.repr ⟨v,cX⟩ t:=λt=>by have:=au (λf=>f t) gk;rw[<-fv,fG] at this;rw[this,Finsupp.finsetSum_apply];exact aH rfl λH _=>by rw[Finsupp.smul_apply,du,bz]
have gw:∑t,(aA t).1 c*aA.repr ⟨v,cX⟩ t=v c:=by{
have bg:(∑t,aA.repr ⟨v,cX⟩ t•(aA t).1) c=v c:=by have:=au (λw:cU=>w.1 c) (aA.sum_repr ⟨v,cX⟩);simpa only[g9,Submodule.coe_smul_of_tower] using this
rw[aJ] at bg;rw[<-bg];exact aH rfl λt _=>by rw[bi,du,bz]}
change ∑t,(aA t).1 c*∑H:bC,aA.repr (π (Z H 1)) t*v H=v c;rw[<-gw];exact aH rfl λt _=>by rw[fL t]}
refine⟨b-bt,λc aK=>by{
have d0:bt c=0:=bo λt _=>by rw[(aA t).2.2 c (by omega),dd]
simp[dB c aK,d0]},
by{
have:dI (b-bt)=dI b-dI bt:=by funext c;simp only[dI,cd,a6,a8,cM,bj];split_ifs<;>abel
rw[this,gu,cB,dF]},
λc aK=>by{
have e6:∀(v:u l r) (ec es:W l r),G v (ec-es)=G v ec-G v es:=λv ec es=>by rw[dN,cG,cv,<-dN]
have fm:a4 p y (b-bt) c=a4 p y b c-a4 p y bt c:=by{
simp only[a4,a6,a8,cM,cA]
by_cases bm:0<c.2.1.val<;>by_cases E:0<c.2.2.val<;>
 simp only[bm,E,↓reduceDIte,e6,bl,cB]<;>abel}
rw[fm]
by_cases cF:aT c=bv
{
have b9:a6 bt c=0:=by{
simp only[a6];split_ifs with bm
{exact bo λt _=>by rw[(aA t).2.2 _ (by simp[aT] at cF ⊢;omega),dd]}
{rfl}}
have cc:a8 bt c=0:=by{
simp only[a8];split_ifs with E
{exact bo λt _=>by rw[(aA t).2.2 _ (by simp[aT] at cF ⊢;omega),dd]}
{rfl}}
simp[a4,b9,cc,bl,gn c,L,cF]}
{
have bE:aT c<bv:=by omega
have b9:a6 bt c=0:=by{
simp only[a6];split_ifs with bm
{exact bo λt _=>by rw[(aA t).2.2 _ (by simp[aT] at bE ⊢;omega),dd]}
{rfl}}
have cc:a8 bt c=0:=by{
simp only[a8];split_ifs with E
{exact bo λt _=>by rw[(aA t).2.2 _ (by simp[aT] at bE ⊢;omega),dd]}
{rfl}}
have d0:bt c=0:=bo λt _=>by rw[(aA t).2.2 c cF,dd]
rw[cN c bE];simp only[a4,b9,cc,d0,a7,bl,aW,bJ]}},
λc=>bQ _ (b8 c) (by{
by_cases cF:aT c=bv
{rw[cF];exact bq _ λt _=>ay _ _ (hρm t)}
{
have:bt c=0:=bo λt _=>by rw[(aA t).2.2 c cF,dd]
rw[this];exact ap _}})⟩}}}
obtain⟨b,dB,dF,cN,b8⟩:=fP 9 (by omega) el;let b4:W l r:=a4 p y b (3,3,3)
have fA:b4∈Y (F 3 x) (i+10) (e+2):=by{
simp only[b4,a4];refine aE _ (aE _ ?_ ?_) ?_
{have:=c0 (b8 (3,3,3));simpa[aT] using this}
{
simp only[a6]
have j:=cm _ (aX 3 b1) p (b8 (3,2,3));rwa[show i+1+aT (3,2,3)+1=i+10 by simp[aT]] at j}
{
simp only[a8]
have j:=cm _ (aX 3 b1) y (b8 (3,3,2));rwa[show i+1+aT (3,3,2)+1=i+10 by simp[aT]] at j}}
have fW:M b4=0:=by{
have bg:M (a4 p y b (3,3,3))+G p (a6 (a4 p y b) (3,3,3))+G y (a8 (a4 p y b) (3,3,3))=0:=ao (je p y b) (3,3,3);have b9:a6 (a4 p y b) (3,3,3)=0:=by simpa[a6] using cN (3,2,3) (by decide)
have cc:a8 (a4 p y b) (3,3,3)=0:=by simpa[a8] using cN (3,3,2) (by decide)
simpa[b9,cc,bl,b4] using bg}
have f8:∃bA:u l r,(bA=p\/bA=y)/\bA ∉ aZ x:=by rcases gv with h | h;exact⟨p,Or.inl rfl,h⟩;exact⟨y,Or.inr rfl,h⟩
obtain⟨bA,fa,ex⟩:=f8;have fx:bA≠0:=λbu=>ex (bu ▸ ap _)
have gF:1<=ak x:=by{
have bE:aG x ⊤<2*U l (⊤:aj l (u l r)):=by by_contra e3;push Not at e3;have fZ:a0 x ⊤:=dk (ev ⊤) e3;exact ex (dE fZ trivial)
have dT:=dL b1 ev;simp[aG,bF,a5] at bE dT ⊢;omega}
have gJ:ak (bA::x)+1=ak x:=by have:=jP b1 ev ex;omega
have fd:b4∈Y (F 3 (bA::x)) (i+10) (e+2):=by{
rw[ef]
have:∀t:ℕ,b4∈Y (aD t bA++F 3 x) (i+10) (e+2):=λt=>by induction t with | zero=>exact fA | succ t fY=>exact eT bA _ _ _ fY
exact this 3}
have eF:aS (F 3 (bA::x)) (i+10) (e+2) b4:=by by_contra d1;have:=eM (bA::x) (λbG cp=>by rcases c1.mp cp with rfl | eu;exact fx;exact b1 bG eu) (i+10) (e+2) ⟨b4,fd,fW,d1⟩;omega
simp only[aS,show e+2≠0 by omega,↓reduceIte] at eF;obtain⟨c3,cY,fl⟩:=eF;have cQ:n (o r)=1:=by simp[n]
have dS:Q (o r)=1:=by simp[Q,n,A]
have dC:T (o r)=1:=by simp[T,n,A]
have e0:∀bG∈a2,bG≠0:=λbG cp=>by{
rcases c1.mp cp with rfl | ab
{exact λbu=>by have:=ao bu (o r);simp[cQ] at this}
{
rcases c1.mp ab with rfl | ax
{exact λbu=>by have:=ao bu (o r);simp[dS] at this}
{
rcases c1.mp ax with rfl | d9
{exact λbu=>by have:=ao bu (o r);simp[dC] at this}
{
obtain⟨bH,fO,rfl⟩:=ba.mp d9
exact λbu=>b1 bH fO (by ext k;simpa[A] using ao bu k.castSucc)}}}}
have eH:P c3∈Y (F 3 a2) (i+10) (e+1):=by{
rw[bL (F 3 a2) (aX 3 e0)]
refine⟨d7 cY.1,λdM=>by rw[cY.2.2 dM];funext I;simp[P],
 λI _=>⟨by simp only[P];split_ifs;exact a1 _ _ _;exact dn (aR _ _ (cY.2.1 _)),
 λd bT=>by{
simp only[P];split_ifs
{exact ap _}
by_cases da:d=D l r
{
rw[da,show z (F 3 a2) (D l r)=9 by{
rw[bc];simp[a2,aI,az,cQ,dS,dC]
have:∀be:ae (u l r),z (be.map (A r)) (D l r)=0:=λbe=>by induction be with | nil=>simp[bS] | cons a be cz=>rw[a9,aI,aw (by simp[az,A]),aQ,cz]
rw[this]},cy];apply (cn _ _ _).mpr;intro aV cT
have fK:=dn (aR _ _ (cY.2.1 (af.filter λe:Fin r=>e.castSucc∈I)));have bg:=cC _ aV cT;have dt:=fK (ar.mp cT);rw[bf,bp _ _ (λ_=>by simp),bO] at dt;have dW:∑k∈af.filter (λk:Fin (r+1)=>k.val<r),aV k=∑k:Fin r,aV k.castSucc:=cE (λk cq=>⟨k.val,(ad.mp cq).2⟩) (λ_ _=>aB _) (λ_ _ _ _ br=>Fin.ext (by simpa using au Fin.val br)) (λc _=>⟨c.castSucc,by simp[c.2],by ext;rfl⟩) (λ_ _=>rfl);rw[dW];simp[bg] at dt;omega}
{
let aF:aj l (u l r):=(d ⊓ D l r).comap (A r)
have dg:aF.map (A r)=d ⊓ D l r:=by{
ext bH;simp only[b0,e4,aF]
exact⟨λ⟨a,ct,br⟩=>br ▸ ct,λ⟨ab,ax⟩=>by{
have di:A r (S r bH)=bH:=by ext m;refine av (by simpa[A] using ax.symm) (λk=>by simp[A,S]) m
exact⟨S r bH,by rwa[di],di⟩}⟩}
have e5:U l aF+1=r:=by{
have dY:d ⊔ D l r=⊤:=by{
by_contra ee;have cW:=fT (hg.mpr ee);rw[bF,a5] at cW;have ew:=dz (d ⊔ D l r);rw[a5] at ew
exact da ((dy eg (by have:=d6 (eg (a:=d) (b:=D l r));omega)).trans
 (dy dG (by have j:=d6 (dG (a:=d) (b:=D l r));rw[bR] at j ⊢;omega)).symm)}
have bm:=df d (D l r);rw[dY,bF,a5,bR] at bm;have eo:dp (A (K:=l) r):=λa b br=>by ext k;simpa[A] using ao br k.castSucc
have:U l aF=U l ↑(d ⊓ D l r):=by rw[<-dg];exact(cu eo aF).symm
omega}
have dU:z (x.map (A r)) d=z x aF:=by{
have ep:∀be:ae (u l r),z (be.map (A r)) d=z be aF:=λbe=>by{
induction be with | nil=>simp[bS] | cons a be cz=>
 rw[a9,aI,aI,cz];simp[show A r a∈d ↔ a∈aF from ⟨λh=>⟨h,by simp[az,A]⟩,λh=>h.1⟩]}
exact ep x}
have gE:z (bA::x) aF<=z a2 d:=by{
simp only[a2,aI,dU]
by_cases dO:bA∈aF
{simp only[dO,↓reduceIte,aQ];split_ifs<;>omega}
{
simp only[dO,↓reduceIte];rcases fa with rfl | rfl
{
by_contra bE;push Not at bE
have d4:n∈d:=by by_contra h;simp[h] at bE;omega
have f4:Q∈d:=by by_contra h;simp[h] at bE;omega
exact dO ⟨by simpa[Q] using bQ _ f4 d4,by simp[az,A]⟩}
{
by_contra bE;push Not at bE
have d4:n∈d:=by by_contra h;simp[h] at bE;omega
have fp:T∈d:=by by_contra h;simp[h] at bE;omega
exact dO ⟨by simpa[T] using bQ _ fp d4,by simp[az,A]⟩}}}
have eK:=fj d aF (dg.symm ▸ fc) (bx (F 3 (bA::x)) ((i+10)-(e+1)) aF (cY.2.1 (af.filter λe:Fin r=>e.castSucc∈I)));rw[show r-U l aF=1 by omega,bc] at eK;exact bd d (by rw[bc];omega) eK}}⟩⟩}
let cf:=fi p y bn b;let b6:=cf-P c3
have ga:M cf=P b4:=by{
rw[ng,dF,bJ];simp only[fi];rw[cw (3,3,3)]
{
funext I
have fy:((3:Fin 4):ℕ)=3:=rfl
simp only[aU,b4,f7,O,fy,show P (0:W l r)=0 by funext J;simp[P],
 bj,aM,aQ,gN,ej,ci,bK,bV]}
{
intro c _ eO;have:a4 p y b c=0:=cN c (by by_contra h;exact eO (by{
rcases c with⟨bY,s,t⟩;simp only[aT] at h;have:=bY.isLt;have:=s.isLt;have:=t.isLt
exact Prod.ext (Fin.ext (show bY.val=3 by omega)) (Prod.ext (Fin.ext (show s.val=3 by omega)) (Fin.ext (show t.val=3 by omega)))}))
funext I
simp only[this,f7,O,show P (0:W l r)=0 by funext J;simp[P],
 bj,aM,aQ,ag]}
{intro h;exact(h (aB _)).elim}}
have f1:∀bG∈n::F 3 a2,bG≠0:=λbG cp=>by{
rcases c1.mp cp with rfl | eu
{exact λbu=>by have:=ao bu (o r);simp[cQ] at this}
{exact aX 3 e0 bG eu}}
have fJ:z (F 3 a2) (D l r)=9:=by{
rw[bc];simp[a2,aI,az,cQ,dS,dC]
have:∀be:ae (u l r),z (be.map (A r)) (D l r)=0:=λbe=>by induction be with | nil=>simp[bS] | cons a be cz=>rw[a9,aI,aw (by simp[az,A]),aQ,cz]
rw[this]}
by_cases gA:e<=i
swap
{
refine⟨0,ap _,a7,by funext I;simp[aC,aY],
by rw[show α=0 from gy.2.2 (by omega)];funext I;simp[ai,aY],
λ_ _ _ _=>ap _⟩}
have eX:∀c:bC,
let t:=O (C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*
V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)) (N (o r) (P (bn c))+P (b c))
t∈Y (n::F 3 a2) (i+10) (e+1)/\(∀d:aj l (u l (r+1)),U l d+1=r+1->d≠D l r->∀I,aq d ((i+10)-(e+1)+1-z (F 3 a2) d) (t I)):=by{
intro c t
have dQ:bn c∈Y (F 3 x) (i+aT c) e:=by{
simp only[bn];split_ifs with h
{
have j:=ek c.2.1.val c.2.2.val h.2
rwa[show i+c.2.1.val+c.2.2.val=i+aT c by simp[aT,h.1];omega] at j}
{exact ap _}}
have c2:b c∈Y (F 3 x) (i+1+aT c) (e+1):=b8 c
have ed:(C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)).IsHomogeneous (9-aT c):=by have ab:=((b5 _ (aU c.1.val*aU c.2.1.val*aU c.2.2.val)).mul ((bZ n).pow (3-c.1.val))).mul (((bZ Q).pow (3-c.2.1.val)).mul ((bZ T).pow (3-c.2.2.val)));convert ab using 1<;>(try ring);simp[aT];omega
have gm:∀m∈(C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)).support,m (o r)<=9-aT c:=λm j=>by have E:=ed (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have eV:∀cZ dq (f:W l r),f∈Y (F 3 x) cZ dq->dq<=cZ->cZ-dq=i-e+aT c->∀d:aj l (u l (r+1)),U l d+1=r+1->d≠D l r->∀I,aq d ((i+10)-(e+1)+1-z (F 3 a2) d) (V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)*P f I):=by{
intro cZ dq f fM _ go d bT b7 I;simp only[P];split_ifs
{rw[ag];exact kR _}
let aF:aj l (u l r):=(d ⊓ D l r).comap (A r)
have dg:aF.map (A r)=d ⊓ D l r:=by{
ext bH;simp only[b0,e4,aF]
exact⟨λ⟨a,ct,br⟩=>br ▸ ct,λ⟨ab,ax⟩=>by{
have di:A r (S r bH)=bH:=by ext m;refine av (by simpa[A] using ax.symm) (λk=>by simp[A,S]) m
exact⟨S r bH,by rwa[di],di⟩}⟩}
have e5:U l aF+1=r:=by{
have dY:d ⊔ D l r=⊤:=by{
by_contra ee;have cW:=fT (hg.mpr ee);rw[bF,a5] at cW;have ew:=dz (d ⊔ D l r);rw[a5] at ew
exact b7 ((dy eg (by have:=d6 (eg (a:=d) (b:=D l r));omega)).trans
 (dy dG (by have j:=d6 (dG (a:=d) (b:=D l r));rw[bR] at j ⊢;omega)).symm)}
have bm:=df d (D l r);rw[dY,bF,a5,bR] at bm;have eo:dp (A (K:=l) r):=λa b br=>by ext k;simpa[A] using ao br k.castSucc
have:U l aF=U l ↑(d ⊓ D l r):=by rw[<-dg];exact(cu eo aF).symm
omega}
have dU:z (x.map (A r)) d=z x aF:=by{
have ep:∀be:ae (u l r),z (be.map (A r)) d=z be aF:=λbe=>by{
induction be with | nil=>simp[bS] | cons a be cz=>
 rw[a9,aI,aI,cz];simp[show A r a∈d ↔ a∈aF from ⟨λh=>⟨h,by simp[az,A]⟩,λh=>h.1⟩]}
exact ep x}
have ei:∀(v:u l (r+1)) (de:ℕ),aq d (if v∈d then de else 0) (V v^de):=λv de=>by{
split_ifs with h;. induction de with | zero=>simp[dv] | succ de fw=>rw[dH];exact eh d fw (gD h)
{exact dv _ _}}
have eR:=fj d aF (dg.symm ▸ fc) (bx (F 3 x) (cZ-dq) aF (fM.2.1 (af.filter λe:Fin r=>e.castSucc∈I)));rw[show r-U l aF=1 by omega,bc] at eR;have gg:=eh d (eh d (eh d (ei n (3-c.1.val)) (ei Q (3-c.2.1.val))) (ei T (3-c.2.2.val))) eR
have fs:z (F 3 a2) d=(if n∈d then 0 else 3)+(if Q∈d then 0 else 3)+(if T∈d then 0 else 3)+3*z x aF:=by rw[bc];simp[a2,aI,dU];split_ifs<;>omega
exact bd d (by rw[fs];simp[aT] at go;split_ifs<;>omega) gg}
have eD:∀d:aj l (u l (r+1)),U l d+1=r+1->d≠D l r->∀I,aq d ((i+10)-(e+1)+1-z (F 3 a2) d) (t I):=by{
intro d bT b7 I;simp only[t,O,bj];rw[show C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)=C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*(V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)) by ring,bk,eC];refine bh d _ (gd d ?_ ?_)
{
simp only[N];split_ifs
{rw[jn];exact bh d _ (eV (i+aT c) e (bn c) dQ (by omega) (by omega) d bT b7 _)}
{rw[ag];exact ap _}}
{exact eV (i+1+aT c) (e+1) (b c) c2 (by omega) (by omega) d bT b7 I}}
have gs:ca (e+1) t:=λI dZ=>by{
simp only[t,O,bj,N];split_ifs with cq
{rw[d7 dQ.1 _ (by have:=cS cq;omega),d7 c2.1 _ dZ,ag,aW,ag]}
{rw[d7 c2.1 _ dZ,aW,ag]}}
refine⟨?_,eD⟩;rw[bL (n::F 3 a2) f1];refine⟨gs,λdM=>by omega,λI dZ=>⟨?_,λd bT=>?_⟩⟩
{
simp only[t,O,bj]
have et:(N (o r) (P (bn c)) I).IsHomogeneous (i-e+aT c):=by{
simp only[N];split_ifs
{
simp only[P];split_ifs
{rw[ag];exact a1 _ _ _}
{
have h:=(b5 _ (ah l (o r) (I.erase (o r)))).mul (dn (aR _ _ (dQ.2.1 (af.filter λe:Fin r=>e.castSucc∈I.erase (o r)))))
rwa[show 0+(i+aT c-e)=i-e+aT c by omega] at h}}
{exact a1 _ _ _}}
have ea:(P (b c) I).IsHomogeneous (i-e+aT c):=by{
simp only[P];split_ifs
{exact a1 _ _ _}
{
have h:=dn (aR _ _ (c2.2.1 (af.filter λe:Fin r=>e.castSucc∈I)))
rwa[show i+1+aT c-(e+1)=i-e+aT c by omega] at h}}
have j:=ed.mul (et.add ea);rwa[show (9-aT c)+(i-e+aT c)=(i+10)-(e+1) by simp[aT];omega] at j}
{
by_cases da:d=D l r
{
rw[da,aI,al (by simp[az,cQ]),fJ,cy]
apply (cn _ _ _).mpr;intro aV cT
have gc:(t I).IsHomogeneous ((i+10)-(e+1)):=by{
simp only[t,O,bj]
have et:(N (o r) (P (bn c)) I).IsHomogeneous (i-e+aT c):=by{
simp only[N];split_ifs
{
simp only[P];split_ifs
{rw[ag];exact a1 _ _ _}
{
have h:=(b5 _ (ah l (o r) (I.erase (o r)))).mul (dn (aR _ _ (dQ.2.1 (af.filter λe:Fin r=>e.castSucc∈I.erase (o r)))))
rwa[show 0+(i+aT c-e)=i-e+aT c by omega] at h}}
{exact a1 _ _ _}}
have ea:(P (b c) I).IsHomogeneous (i-e+aT c):=by{
simp only[P];split_ifs
{exact a1 _ _ _}
{
have h:=dn (aR _ _ (c2.2.1 (af.filter λe:Fin r=>e.castSucc∈I)))
rwa[show i+1+aT c-(e+1)=i-e+aT c by omega] at h}}
have j:=ed.mul (et.add ea);rwa[show (9-aT c)+(i-e+aT c)=(i+10)-(e+1) by simp[aT];omega] at j}
have dR:aV (o r)<=9:=by{
simp only[t,O,bj] at cT;obtain⟨bW,cj,bB,bI,rfl⟩:=c9.mp (db _ _ cT);have ab:=gm bW cj
have ax:bB (o r)=0:=by{
rcases dD.mp (eB bI) with bP | ck
{
simp only[N] at bP;split_ifs at bP
{
rw[ar,c7] at bP
have co:=ar.mpr λbu=>bP (by rw[bu,ag]);simp only[P] at co;split_ifs at co;simp at co;exact cC _ bB co}
{simp at bP}}
{simp only[P] at ck;split_ifs at ck;simp at ck;exact cC _ bB ck}}
simp[ax];omega}
have dt:=gc (ar.mp cT);rw[bf,bp _ _ (λ_=>by simp),bO] at dt;have dW:∑k∈af.filter (λk:Fin (r+1)=>k.val<r),aV k=∑k:Fin r,aV k.castSucc:=cE (λk cq=>⟨k.val,(ad.mp cq).2⟩) (λ_ _=>aB _) (λ_ _ _ _ br=>Fin.ext (by simpa using au Fin.val br)) (λcL _=>⟨cL.castSucc,by simp[cL.2],by ext;rfl⟩) (λ_ _=>rfl);rw[dW];simp at dt;omega}
{exact bd d (by rw[aI];omega) (eD d bT da I)}}}
have f6:cf∈Y (n::F 3 a2) (i+10) (e+1):=bq _ λc _=>(eX c).1;have fH:∀d bT b7 I,aq d ((i+10)-(e+1)+1-z (F 3 a2) d) (cf I):=λd bT b7 I=>by simp only[cf,fi,aJ];exact bq _ λc _=>(eX c).2 d bT b7 I
have eG:∀I aV,aV∈(P c3 I).support->aV (o r)=0:=λI aV j=>by simp only[P] at j;split_ifs at j;simp at j;exact cC _ aV j
have fB:aC 9 cf=0:=funext λI=>by{
simp only[cf,fi,aC,aJ,d2,aM];refine bo λc _=>?_;simp only[O,bj,N,aO,bX,dK,and_false,exists_false,↓reduceIte,aQ]
by_cases dJ:c=(0,0,0)
{subst dJ;simp[show b (0,0,0)=0 by exact dB (0,0,0) (by decide),P,aY]}
{
have dR:∀aV∈(C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)*P (b c) (I.map am)).support,aV (o r)<9:=λaV j=>by{
obtain⟨bW,cj,bB,bI,rfl⟩:=c9.mp (db _ _ j);simp only[P] at bI;split_ifs at bI;simp at bI
have ab:bW (o r)<=9-aT c:=by have ey:=((b5 _ (aU c.1.val*aU c.2.1.val*aU c.2.2.val)).mul ((bZ n).pow (3-c.1.val))).mul (((bZ Q).pow (3-c.2.1.val)).mul ((bZ T).pow (3-c.2.2.val)));have E:=(by rw[show 9-aT c=(0+1*(3-c.1.val))+(1*(3-c.2.1.val)+1*(3-c.2.2.val)) by simp[aT];omega];rw[bk (C _*V n^(3-c.1.val))];exact ey:(C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)).IsHomogeneous (9-aT c)) (ar.mp cj);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>bW k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have ax:=cC _ bB bI
have fq:0<aT c:=by{
rcases c with⟨bY,s,t⟩;by_contra bg;simp only[aT] at bg
exact dJ (Prod.ext (Fin.ext (show bY.val=0 by simp;omega)) (Prod.ext (Fin.ext (show s.val=0 by simp;omega)) (Fin.ext (show t.val=0 by simp;omega))))}
simp[ax];omega}
exact dx dR}}
have ft:ai 9 cf=α:=funext λI=>by{
simp only[cf,fi,ai,aJ,d2];rw[cw (0,0,0)]
{
simp only[O,bj,aU,ci,bV,bK,hr,show b (0,0,0)=0 by exact dB (0,0,0) (by decide),show P (0:W l r)=0 by funext J;simp[P],
aM,aW,N,cD,↓reduceIte,
dX (by simp[aO]:o r ∉ I.map am),
fb,bn,hq,aQ,ch,and_self,e2]
have f9:aN 9 (V n^3*V Q^3*V T^3)=1:=by{
have eE:∀m∈(V n^3).support,m (o r)<=3:=λm j=>by have E:=(bZ n).pow 3 (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have eY:∀m∈(V Q^3).support,m (o r)<=3:=λm j=>by have E:=(bZ Q).pow 3 (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have fR:∀m∈(V T^3).support,m (o r)<=3:=λm j=>by have E:=(bZ T).pow 3 (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have ab:∀(v:u l (r+1)),v (o r)=1->aN 3 (V v^3)=1:=λv gx=>by{
have d9:aN 1 (V v)=1:=by{
apply MvPolynomial.ext;intro m;rw[bD,V,fQ,cw (o r)]
{
rw[c7,coeff_X,gx,bK];by_cases dV:m=0
{subst dV;rw[aw (by ext k;refine av (by simp) (λH=>by simp[H.2,aO]) k),coeff_one,aw rfl]}
{rw[al (λbr=>dV (by ext H;have:=au (λcK:Fin (r+1)→₀ℕ=>cK H.castSucc) br;simpa[H.2,aO] using this.symm)),coeff_one,al (Ne.symm dV)]}}
{intro k _ cq;rw[c7,coeff_X,al (λbr=>cq (by{have:=au (λcK:Fin (r+1)→₀ℕ=>cK (o r)) br;simpa[cs (Ne.symm cq)] using this})),ag]}
{intro h;exact(h (aB _)).elim}}
have dm:∀m∈(V v).support,m (o r)<=1:=λm j=>by have E:=bZ v (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have fV:∀m∈(V v^2).support,m (o r)<=2:=λm j=>by rw[pow_two] at j;obtain⟨bW,cj,bB,bI,rfl⟩:=c9.mp (db _ _ j);have:=dm bW cj;have:=dm bB bI;simp;omega
rw[show V v^3=V v^2*V v by ring,en fV dm,
 show V v^2=V v*V v by ring,en dm dm,d9,bK,bK]}
have gb:∀m∈(V n^3*V Q^3).support,m (o r)<=6:=λm j=>by obtain⟨bW,cj,bB,bI,rfl⟩:=c9.mp (db _ _ j);have:=eE bW cj;have:=eY bB bI;simp;omega
rw[en gb fR,en eE eY,ab n cQ,ab Q dS,ab T dC,bK,bK]}
rw[show (V n^3*V Q^3*V T^3)*(C (ah l (o r) (I.map am))*a3 aP (α I))=C (ah l (o r) (I.map am))*((V n^3*V Q^3*V T^3)*a3 aP (α I)) by ring,
 cO,
 en (m₁:=9) (m₂:=0) (λm j=>by have E:=((bZ n).pow 3 |>.mul ((bZ Q).pow 3) |>.mul ((bZ T).pow 3)) (ar.mp j);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>m k) (λ_ _=>ch _) (aB (o r));simp at E;omega) (λm j=>dP (cC _ m j)),
 f9,bK,eZ,aw rfl]
have f0:ah l (o r) (I.map am)=(-1:l)^I.card:=by{
have fU:∀w∈I.map am,w<o r:=λw dM=>by obtain⟨a,_,rfl⟩:=bX.mp dM;exact gB a
rw[ah,iz fU,dh]}
rw[f0,<-bk,<-aL,<-cr,<-cJ,cI];simp}
{
intro c _ dJ
have dR:∀aV∈(O (C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)) (N (o r) (P (bn c))+P (b c)) (insert (o r) (I.map am))).support,aV (o r)<9:=λaV j=>by{
obtain⟨bW,cj,bB,bI,rfl⟩:=c9.mp (db _ _ j)
have ab:bW (o r)<=9-aT c:=by have ey:=((b5 _ (aU c.1.val*aU c.2.1.val*aU c.2.2.val)).mul ((bZ n).pow (3-c.1.val))).mul (((bZ Q).pow (3-c.2.1.val)).mul ((bZ T).pow (3-c.2.2.val)));have E:=(by rw[show 9-aT c=(0+1*(3-c.1.val))+(1*(3-c.2.1.val)+1*(3-c.2.2.val)) by simp[aT];omega];rw[bk (C _*V n^(3-c.1.val))];exact ey:(C (aU c.1.val*aU c.2.1.val*aU c.2.2.val)*V n^(3-c.1.val)*V Q^(3-c.2.1.val)*V T^(3-c.2.2.val)).IsHomogeneous (9-aT c)) (ar.mp cj);rw[bf,bp _ _ (λ_=>by simp)] at E;have:=dA (f:=λk=>bW k) (λ_ _=>ch _) (aB (o r));simp at E;omega
have ax:bB (o r)=0:=by{
rcases dD.mp (eB bI) with bP | ck
{
simp only[N] at bP;split_ifs at bP
{
rw[ar,c7] at bP
have co:=ar.mpr λbu=>bP (by rw[bu,ag]);simp only[P] at co;split_ifs at co;simp at co;exact cC _ bB co}
{simp at bP}}
{simp only[P] at ck;split_ifs at ck;simp at ck;exact cC _ bB ck}}
have fq:0<aT c:=by{
rcases c with⟨bY,s,t⟩;by_contra bg;simp only[aT] at bg
exact dJ (Prod.ext (Fin.ext (by simp;omega)) (Prod.ext (Fin.ext (by simp;omega)) (Fin.ext (by simp;omega))))}
simp[ax];omega}
rw[dx dR]}
{intro h;exact(h (aB _)).elim}}
refine⟨b6,bQ _ f6 (eT n _ _ _ eH),by simp[b6,cA,ga,e8,fl],
by simp[b6,eI,fB,show aC 9 (P c3)=0 by funext I;exact dx λm j=>by rw[eG _ m j];omega],
by simp[b6,d3,ft,show ai 9 (P c3)=0 by funext I;simp only[ai,aM];rw[dx λm j=>by rw[eG _ m j];omega,ag]],
λd bT b7 I=>gP d (fH d bT b7 I) (by{have:=bx (F 3 a2) ((i+10)-(e+1)) d (eH.2.1 I);rwa[show r+1-U l d=1 by omega] at this})⟩}
lemma ip {c:Type*} [aa c] {d:ℕ} (R:ac (Fin (d+1)) c) (j:ℕ) (α:Fin d→₀ℕ):coeff α ((jQ c d R).coeff j)=coeff (Finsupp.cons j α) R:=by{
induction R using lI generalizing j α with
| add p G y x=>{
simp only[bY,Polynomial.coeff_add,coeff_add,y,x]}
| monomial m k=>{
rw[jH,eval₂Hom_monomial];have E:(m.prod λu F=>
 (dc (Polynomial.X:fS (ac (Fin d) c)) (λe=>Polynomial.C (X e)) u)^F)=
 kc (m 0) (monomial (Finsupp.tail m) 1):=by{rw[jj,ko (fE m.support) (λu _ hi=>by rw[jS.mp hi,ej])];rw[nm];simp only[jf,jg,<-de,<-eM];rw[<-Polynomial.C_mul_X_pow_eq_monomial,bz];congr 1;rw[fd,bV,bK,jj,ko (fE (Finsupp.tail m).support) (λe _ hj=>by rw[jS.mp hj,ej])];rfl}
have D:(Polynomial.C.comp (C:c→+*ac (Fin d) c)) k*kc (m 0) (monomial (Finsupp.tail m) 1)=kc (m 0) (monomial (Finsupp.tail m) k):=by change Polynomial.C (C k)*_=_;rw[Polynomial.C_mul_monomial,k5,ci]
have A:Finsupp.cons (m 0) (Finsupp.tail m)=m:=by ext z;refine dc ?_ ?_ z<;>simp[kn]
rw[E,D,Polynomial.coeff_monomial,dj]
by_cases h:m 0=j
{
rw[aw h,dj]
by_cases i:Finsupp.tail m=α
{rw[aw i,aw (by rw[<-h,<-i,A])]}
{rw[al i,al (λo=>i (by ext e;have:=au (λn=>n e.succ) o;simpa[kn,m2] using this))]}}
{rw[al h,eL,al (λo=>h (by have:=au (λn=>n 0) o;simpa[m3] using this))]}}}
lemma lg {c:Type*} [aa c] {d:ℕ} (R:ac (Fin (d+1)) c) (t:c) (e:Fin d->c):Polynomial.eval t (Polynomial.map (eval e) (jQ c d R))=eval (Fin.cons t e) R:=by{
induction R using fU with
| C u=>simp[jH]
| add p o j k=>simp only[bY,Polynomial.map_add,Polynomial.eval_add,j,k]
| mul_X p h i=>{
simp only[aL,Polynomial.map_mul,Polynomial.eval_mul,i,eval_X];congr 1;rw[jH,eval₂Hom_X'];refine dc ?_ ?_ h
{simp[jf,Fin.cons_zero]}
{intro n;simp[jg,Fin.cons_succ]}}}
lemma jB {j:Type*} [bb j] {k:ℕ} (i:Fin k->an j) (R:ac (Fin k) j) (F:R≠0) (G:∀c,R.degreeOf c<(i c).card):∃E:Fin k->j,(∀c,E c∈i c)/\eval E R≠0:=by{
induction k with
| zero=>{
refine⟨fO,λc=>fO c,?_⟩;have z:R=C (coeff 0 R):=by{
conv_lhs=>rw[ek R]
rw[cw 0]
{simp}
{intro m _ n;exact(n (Subsingleton.elim m 0)).elim}
{intro Q;simp[fG.mp Q]}}
have L:coeff 0 R≠0:=λe=>F (by rw[z,e,bH]);rw[z,eval_C];exact L}
| succ k N=>{
let A:=jQ j k;let d:fS (ac (Fin k) j):=A R;have Y:d≠0:=λe=>F (A.injective (by simpa[d] using e));have S:d.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr Y;have W:∀c:Fin k,d.leadingCoeff.degreeOf c<(i c.succ).card:=by{
intro c;have P:d.leadingCoeff.degreeOf c<=R.degreeOf c.succ:=by{
rw[Polynomial.leadingCoeff,jL];intro α O;have ab:Finsupp.cons d.natDegree α∈R.support:=by rw[ar];intro e;have:=ip R d.natDegree α;rw[e] at this;exact(ar.mp O) this
have D:=lq c.succ ab;simpa[m2] using D}
exact ia P (G c.succ)}
obtain⟨o,af,T⟩:=N (λc=>i c.succ) d.leadingCoeff S W;let h:fS j:=d.map (eval o);have J:h≠0:=λe=>T (by{have u:h.coeff d.natDegree=0:=au (λp:fS j=>p.coeff d.natDegree) e;rw[Polynomial.coeff_map] at u;exact u})
have al:h.natDegree<(i 0).card:=by{
have D:h.natDegree<=d.natDegree:=Polynomial.natDegree_map_le;have ah:d.natDegree=R.degreeOf 0:=by{
apply dk
{rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro am ai;ext α;rw[ip,eL];by_contra n;have:=lq 0 (ar.mpr n);simp[m3] at this;omega}
{
rw[jL];intro m Z;have n:coeff (Finsupp.tail m) (d.coeff (m 0))≠0:=by{
rw[ip];have:Finsupp.cons (m 0) (Finsupp.tail m)=m:=by ext M;refine dc ?_ ?_ M<;>simp[kn]
rw[this];exact ar.mp Z}
have H:d.coeff (m 0)≠0:=λe=>n (by simp[e]);exact Polynomial.le_natDegree_of_ne_zero H}}
have u:=G 0;omega}
have ad:∃t∈i 0,h.eval t≠0:=by{
by_contra y;push Not at y;have ag:(i 0).card<=h.roots.card:=by{
calc (i 0).card=((i 0).val).card:=rfl
_<=h.roots.card:=by refine Multiset.card_le_card ?_;rw[Multiset.le_iff_subset (Finset.nodup _)];intro t x;exact(Polynomial.mem_roots J).mpr (y t x)}
have:=Polynomial.card_roots' h;omega}
obtain⟨t,x,ak⟩:=ad;refine⟨Fin.cons t o,λc=>dc x (λU=>af U) c,?_⟩;have V:h.eval t=eval (Fin.cons t o) R:=by exact lg R t o
rwa[<-V]}}
lemma j5 {o:Type*} [bb o] {k:ℕ} (n:Fin k->ℕ) (aS:∀c,1<=n c) (y:Fin k->fS o) (aU:∀c,(y c).natDegree<n c) (f:ac (Fin k) o):∃R:ac (Fin k) o,(∀c,R.degreeOf c<n c)/\(∀d:Fin k->o,(∀c,d c^n c=(y c).eval (d c))->eval d R=eval d f)/\(∀m:Fin k→₀ℕ,f.totalDegree<=m.sum (λ_ e=>e)->(∀c,m c<n c)->coeff m R=coeff m f):=by{
classical
let isBad (m:Fin k→₀ℕ):Prop:=∃c:Fin k,n c<=m c;let z (i:ℕ) (p:ac (Fin k) o):an (Fin k→₀ℕ):=
 p.support.filter λm=>isBad m/\m.sum (λ_ e=>e)=i
have ap:∀(i B:ℕ) (p:ac (Fin k) o),(∀m∈p.support,isBad m->m.sum (λ_ e=>e)<=i)->(z i p).card<=B->∃R:ac (Fin k) o,(∀c,R.degreeOf c<n c)/\(∀d:Fin k->o,(∀c,d c^n c=(y c).eval (d c))->eval d R=eval d p)/\(∀m:Fin k→₀ℕ,i<=m.sum (λ_ e=>e)->(∀c,m c<n c)->coeff m R=coeff m p):=by{
intro i;induction i using j8 with
| h i au=>{
intro B;induction B with
| zero=>{
intro p J av
by_cases az:i=0
{
subst az;have aV:∀m∈p.support,∀c,m c<n c:=λm u c=>by by_contra S;push Not at S;have a1:=J m u ⟨c,S⟩;have ay:0<(z 0 p).card:=eb.mpr ⟨m,ad.mpr ⟨u,⟨c,S⟩,by omega⟩⟩;omega
exact⟨p,λc=>by{
have aX:p.degreeOf c<=n c-1:=by rw[jL];intro m u;have:=aV m u c;omega
have:=aS c;omega},
λ_ _=>rfl,λ_ _ _=>rfl⟩}
{
have aG:∀m∈p.support,isBad m->m.sum (λ_ e=>e)<=i-1:=λm u ai=>by{
have aX:=J m u ai;by_contra aT;push Not at aT;have aP:m.sum (λ_ e=>e)=i:=by omega
have ay:0<(z i p).card:=eb.mpr ⟨m,ad.mpr ⟨u,ai,aP⟩⟩;omega}
obtain⟨R,L,N,M⟩:=au (i-1) (by omega) (z (i-1) p).card p aG el;exact⟨R,L,N,λm u aC=>M m (by omega) aC⟩}}
| succ B ab=>{
intro p J av
by_cases F:(z i p).Nonempty
{
obtain⟨m,af⟩:=F;obtain⟨u,⟨c,hi⟩,hmD⟩:=ad.mp af;let x:Fin k→₀ℕ:=m-bn c (n c);let A:ac (Fin k) o:=mJ (X c) (y c);let H:=(p-monomial m (coeff m p))+monomial x (coeff m p)*A;have ah:x+bn c (n c)=m:=by{
ext G;by_cases Z:G=c
{subst Z;simp[x];omega}
{simp[x,cs Z]}}
have Q:∀j∈(monomial x (coeff m p)*A).support,j.sum (λ_ e=>e)< i:=by{
intro j E;obtain⟨aq,ao,aD,ag,rfl⟩:=c9.mp (db _ _ E);have aA:aq=x:=by by_contra V;exact(ar.mp ao) (by simp[dj,Ne.symm V])
subst aA;have aY:A=∑t∈(y c).support,monomial (bn c t) ((y c).coeff t):=by simp only[A,l9,Polynomial.eval₂_eq_sum,MvPolynomial.algebraMap_eq];exact aH rfl λt _=>by dsimp only;rw[hf,k5,ci]
rw[aY] at ag;obtain⟨t,aK,aZ⟩:=fm.mp (fN ag);have aJ:aD=bn c t:=by by_contra V;exact(ar.mp aZ) (by simp[dj,Ne.symm V])
rw[aJ];have a0:t<n c:=ia (Polynomial.le_natDegree_of_mem_supp t aK) (aU c);have D:(x+bn c (n c)).sum (λ_ e=>e)=i:=by rw[ah,hmD]
rw[j3 (λ_=>rfl) (λ_ _ _=>rfl),Finsupp.sum_single_index rfl] at D ⊢;omega}
have aO:∀d:Fin k->o,(∀G,d G^n G=(y G).eval (d G))->eval d H=eval d p:=by{
intro d P;have aN:eval d A=(y c).eval (d c):=by change eval d (mJ (X c) (y c))=(y c).eval (d c);rw[l9,Polynomial.hom_eval₂,eval_X,show (eval d).comp (algebraMap o (ac (Fin k) o))=RingHom.id o by ext a3;simp];rfl
have aE:eval d (monomial m (coeff m p))=eval d (monomial x (coeff m p)*A):=by{
rw[aL,aN,<-P c,show d c^n c=eval d (X c^n c) by simp,
 <-aL,hf,monomial_mul,ci,ah]}
simp only[H,bY,fh];rw[aE];ring}
have aM:∀j∈H.support,isBad j->j.sum (λ_ e=>e)<=i:=by{
intro j E W;rcases dD.mp (eB E) with D | ax
{
have aR:j∈p.support:=by{
rw[ar,coeff_sub] at D;by_cases ak:j=m
{subst ak;simp at D}
{simp[dj,Ne.symm ak] at D;exact ar.mpr D}}
exact J j aR W}
{exact gT (Q j ax)}}
have aF:z i H ⊆ (z i p).erase m:=by{
intro j E;obtain⟨O,W,aB⟩:=ad.mp E;have am:j≠m:=λT=>by subst T;rw[ar,coeff_add,coeff_sub,dj,aw rfl,bJ,aQ] at O;have:=Q j (ar.mpr O);omega
refine a2.mpr ⟨am,ad.mpr ⟨?_,W,aB⟩⟩;rw[ar,coeff_add,coeff_sub,dj,al (Ne.symm am),cB] at O;have U:coeff j (monomial x (coeff m p)*A)=0:=by by_contra F;have:=Q j (ar.mpr F);omega
rw[U,aW] at O;exact ar.mpr O}
have aI:(z i H).card<=B:=by have D:=Finset.card_le_card aF;rw[cS af] at D;omega
obtain⟨R,L,N,M⟩:=ab H aM aI;refine⟨R,L,λd P=>(N d P).trans (aO d P),λj E Y=>?_⟩;rw[M j E Y,coeff_add,coeff_sub,dj,al (λT=>by subst T;have:=Y c;omega),cB];have U:coeff j (monomial x (coeff m p)*A)=0:=by by_contra F;have:=Q j (ar.mpr F);omega
rw[U,aW]}
{rw[lH] at F;exact ab p J (by rw[F,kz];exact ch _)}}}}
obtain⟨R,L,N,M⟩:=ap f.totalDegree (z f.totalDegree f).card f (λm u _=>by rw[g0];exact ed (f:=λs:Fin k→₀ℕ=>s.sum λ_ e=>e) u) el;exact⟨R,L,N,M⟩}
set_option maxHeartbeats 800000 in
lemma lU {h:Type*} [bb h] [cR h] (aM:0<ringChar h) (bq:ringChar h<fL h)
 {d:ℕ} (x:d5 (Fin d) (Fin d) h) (aQ:IsUnit x.det) (a b:Fin d->h):
 ∃k:Fin d->h,(∀c,k c≠a c)/\(∀c,x.mulVec k c≠b c):=by{
classical
let p:=ringChar h
haveI:CharP h p:=ringChar.charP h
haveI:NeZero p:=⟨aM.ne'⟩
haveI:cV (cH p):=CharP.char_is_prime_of_pos h p
have ap:cH p:=Fact.out;let n:Fin d->ac (Fin d) h:=λc=>V (x c);let L:ac (Fin d) h:=∏c:Fin d,(n c-C (b c));let D:ac (Fin d) h:=∏c:Fin d,n c
have ba:∃A:Fin d→₀ℕ,(∀c,A c<p)/\coeff A D≠0:=by{
let O:Ideal (ac (Fin d) h):=
 jp ((λc:Fin d=>(X c:ac (Fin d) h)^p) ''Set.univ)
have aT:∀y∈O,∀m:Fin d→₀ℕ,(∀c,m c<p)->coeff m y=0:=by{
intro y W;refine dU ?_ (λ_ _=>by simp) (λ_ _ _ _ z h2 m o=>by rw[coeff_add,z m o,h2 m o,aW]) (λs k _ F m o=>by{
rw[du,fP];refine bo λG Y=>?_;have U:=cX.mem_antidiagonal.mp Y
have aG:∀c,G.2 c<p:=λc=>by have z:=au (λy:Fin d→₀ℕ=>y c) U;simp only[dq] at z;have:=o c;omega
rw[F G.2 aG,ag]}) W
rintro _ ⟨c,_,rfl⟩ m o;dsimp only;rw[hf,dj]
exact al λad=>by have z:=au (λy:Fin d→₀ℕ=>y c) ad;simp only[fy] at z;have:=o c;omega}
have aU:∀(N:u h d→ₗ[h] u h d) (y:ac (Fin d) h),y∈O->aF N y∈O:=by{
intro N y W;refine dU ?_ (by simp) (λ_ _ _ _ z h2=>by rw[bY];exact ga _ z h2) (λs k _ F=>by rw[du,aL];exact fF _ _ F) W;rintro _ ⟨c,_,rfl⟩;rw[de,linSubst_X,V]
have aN:(∑j:Fin d,C (N (Z c 1) j)*X j)^p=∑j:Fin d,C (N (Z c 1) j^p)*X j^p:=by{
have ak:∀(i:an (Fin d)) (ah:Fin d->ac (Fin d) h),(∑j∈i,ah j)^p=∑j∈i,ah j^p:=λi ah=>by{
induction i using b3 with
| empty=>simp[zero_pow ap.ne_zero]
| insert k i F P=>rw[ce F,add_pow_char,P,ce F]}
rw[ak];exact aH rfl λj _=>by rw[mul_pow,de]}
rw[aN];exact kX _ λj _=>fF _ _ (fp ⟨j,trivial,rfl⟩)}
have a5:D ∉ O:=by{
intro a9;let T:u h d→ₗ[h] u h d:=jh x.transpose;let az:u h d→ₗ[h] u h d:=jh x⁻¹.transpose
have bj:D=aF T (∏c:Fin d,X c):=by rw[eM];refine dZ rfl λc _=>?_;rw[linSubst_X];change V (x c)=V (T (Z c 1));congr 1;funext j;simp only[T,Matrix.toLin'_apply,h8,dotProduct,Matrix.transpose_apply,dr,mul_ite,ci,ag,mY,aB,↓reduceIte]
have aR:az.comp T=LinearMap.id:=by change (jh x⁻¹.transpose).comp (jh x.transpose)=LinearMap.id;rw[<-Matrix.toLin'_mul,<-Matrix.transpose_mul,Matrix.mul_nonsing_inv x aQ,Matrix.transpose_one,Matrix.toLin'_one]
have a7:(∏c:Fin d,(X c:ac (Fin d) h))∈O:=by have:=aU az D a9;rwa[bj,<-AlgHom.comp_apply,i1,aR,jb,nr] at this
let H:Fin d→₀ℕ:=ax.symm λ_=>1;have ai:=aT _ a7 H (λc=>by simp[H];exact ap.one_lt)
have bi:coeff H (∏c:Fin d,(X c:ac (Fin d) h))=1:=by{
have aJ:(∏c:Fin d,(X c:ac (Fin d) h))=monomial H 1:=by rw[fd,bV,bK,hC H (fE _) _ (λ_ _=>ej _)];exact dZ rfl λc _=>by simp[H]
rw[aJ,dj,aw rfl]}
exact one_ne_zero (bi.symm.trans ai)}
by_contra ay;push Not at ay;apply a5;rw[ek D];refine kX _ λm o=>?_
have bl:∃c:Fin d,p<=m c:=by by_contra M;push Not at M;exact(ar.mp o) (ay m M)
obtain⟨c,E⟩:=bl
have bm:monomial m (coeff m D)=monomial (m-bn c p) (coeff m D)*X c^p:=by{
rw[hf,monomial_mul,ci]
have aI:m-bn c p+bn c p=m:=by{
ext j;by_cases aV:j=c
{subst j;simp;omega}
{simp[cs aV]}}
rw[aI]}
rw[bm];exact fF _ _ (fp ⟨c,trivial,rfl⟩)}
obtain⟨A,a3,ao⟩:=ba
have a8:D.IsHomogeneous d:=by have:=IsHomogeneous.prod af n (λ_=>1) λc _=>bZ (x c);simpa using this
have aZ:A.sum (λ_ e=>e)=d:=by have aP:=a8 ao;simpa[bf,fr] using aP
have br:L.totalDegree<=d:=by{
have ak:∀(i:an (Fin d)),(∏c∈i,(n c-C (b c))).totalDegree<=i.card:=λi=>by{
induction i using b3 with
| empty=>simp
| insert c i E P=>{
rw[ep E,dJ E]
have z:(n c-C (b c)).totalDegree<=1:=by{
refine bM (gl _ _) (max_le ?_ (by simp))
rw[g0];exact ee λm o=>by have:=bZ (x c) (ar.mp o);simpa[bf,fr] using dP this}
exact bM (gm _ _) (by omega)}}
simpa using ak af}
have aE:coeff A L=coeff A D:=by{
have bc:∀(i:an (Fin d)) (m:Fin d→₀ℕ),m.sum (λ_ e=>e)=i.card->coeff m (∏c∈i,(n c-C (b c)))=coeff m (∏c∈i,n c):=λi=>by{
induction i using b3 with
| empty=>intro _ _;simp
| insert c i E P=>{
intro m o;rw[ep E,ep E,sub_mul,coeff_sub]
have bu:(∏j∈i,(n j-C (b j))).totalDegree<=i.card:=by{
clear E o P m;induction i using b3 with
| empty=>simp
| insert k N F aK=>{
rw[ep F,dJ F]
have z:(n k-C (b k)).totalDegree<=1:=by{
refine bM (gl _ _) (max_le ?_ (by simp))
rw[g0];exact ee λbt aO=>by have:=bZ (x k) (ar.mp aO);simpa[bf,fr] using dP this}
exact bM (gm _ _) (by rw[et];exact h7 aK z)}}
have ai:coeff m (C (b c)*∏j∈i,(n j-C (b j)))=0:=by rw[c7];by_contra a6;have be:coeff m (∏j∈i,(n j-C (b j)))≠0:=λQ=>a6 (by rw[Q,ag]);have bs:m.sum (λ_ e=>e)<=(∏j∈i,(n j-C (b j))).totalDegree:=ed (f:=λs:Fin d→₀ℕ=>s.sum λ_ e=>e) (ar.mpr be);rw[dJ E] at o;omega
rw[ai,cB,fP,fP];refine aH rfl λG Y=>?_
by_cases aq:coeff G.1 (n c)=0
{simp[aq]}
{
have bp:G.1.sum (λ_ e=>e)=1:=by{have:=bZ (x c) aq;simpa[bf,fr] using this}
have U:=cX.mem_antidiagonal.mp Y;have aD:=au (λy:Fin d→₀ℕ=>y.sum (λ_ e=>e)) U;rw[j3 (λ_=>rfl) (λ_ _ _=>rfl)] at aD;rw[dJ E] at o;rw[P G.2 (by omega)]}}}
exact bc af A (by simpa using aZ)}
let i:Fin d->an h:=λc=>af.erase (a c);have ab:∀c,(i c).card=fL h-1:=λc=>cS (aB _);let J:Fin d->fS h:=λc=>∏t∈i c,(Polynomial.X-Polynomial.C t);have av:∀c,(J c).Monic:=λc=>Polynomial.monic_prod_of_monic _ _ λt _=>lR t
have aS:∀c,(J c).natDegree=(i c).card:=λc=>by rw[Polynomial.natDegree_prod _ _ λt _=>(lR t).ne_zero];simp[Polynomial.natDegree_X_sub_C]
let S:Fin d->fS h:=λc=>Polynomial.X^(i c).card-J c
have bk:∀c,(S c).natDegree<(i c).card:=λc=>by{
have a4:(Polynomial.X^(i c).card:fS h).degree=(J c).degree:=by rw[lS,lC (av c).ne_zero,aS c]
have M:=Polynomial.degree_sub_lt a4 (fe _ Polynomial.X_ne_zero) (by rw[Polynomial.leadingCoeff_X_pow,(av c).leadingCoeff])
by_cases am:S c=0
{rw[am,Polynomial.natDegree_zero,ab];omega}
{
rw[lC am,lS] at M
exact_mod_cast M}}
obtain⟨R,aY,bd,aX⟩:=j5 (λc=>(i c).card) (λc=>by rw[ab];omega) S bk L
have a0:coeff A R≠0:=by rw[aX A (by omega) (λc=>by rw[ab];have:=a3 c;omega),aE];exact ao
have bg:R≠0:=λQ=>a0 (by simp[Q]);obtain⟨k,aA,aC⟩:=jB i R bg aY
have bh:eval k L≠0:=by{
rw[<-bd k λc=>by{
have a1:(J c).eval (k c)=0:=by simp only[J,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C];exact g6 (aA c) (bJ _)
simp[S,a1]}]
exact aC}
refine⟨k,λc=>(a2.mp (aA c)).1,λc Q=>bh ?_⟩;simp only[L,eM];refine g6 (aB c) ?_
have ad:eval k (n c)=x.mulVec k c:=by simp[n,V,h8,dotProduct]
rw[fh,ad,eval_C,Q,bJ]}
lemma j0 {G m B:ℕ} (f:Fin G->ac (Fin m) ℤ) (i:an (Fin G)) (y:Fin m->ℕ) (O:∀c,y c<=B):coeff (ax.symm y) (∏d∈i,f d)=∑e∈af.filter (λe:Fin G->Fin m->Fin (B+1)=>
 (∀d ∉ i,∀c,(e d c).val=0)/\(∀c,∑d∈i,(e d c).val=y c)),
 ∏d∈i,coeff (ax.symm λc=>(e d c).val) (f d):=by{
classical
induction i using b3 generalizing y with
| empty=>{
by_cases M:y=0
{
subst M;simp only[m6,hX,h4,forall_const,f3,dl];have av:ax.symm (0:Fin m->ℕ)=0:=by ext c;simp
rw[av,coeff_one,aw rfl,cw (λ_ _=>(0:Fin (B+1)))]
{intro e E H;exfalso;apply H;funext d c;exact Fin.ext ((ad.mp E).2.1 d c)}
{intro k;exfalso;exact k (ad.mpr ⟨aB _,λ_ _=>rfl,λ_=>rfl⟩)}}
{
have H:(0:Fin m→₀ℕ)≠ax.symm y:=by{intro k;apply M;ext c;simpa using (au (λj:Fin m→₀ℕ=>j c) k).symm}
simp only[m6,coeff_one,H,↓reduceIte];symm;exact bo λe E=>by exfalso;apply M;ext c;exact((ad.mp E).2.2 c).symm}}
| insert a i x Z=>{
rw[ep x,fP];have az:∀h∈cX.antidiagonal (ax.symm y),coeff h.1 (f a)*coeff h.2 (∏d∈i,f d)=∑e∈af.filter (λe:Fin G->Fin m->Fin (B+1)=>
 (∀d ∉ insert a i,∀c,(e d c).val=0)/\(∀c,∑d∈insert a i,(e d c).val=y c)/\(∀c,(e a c).val=h.1 c)),
 ∏d∈insert a i,coeff (ax.symm λc=>(e d c).val) (f d):=by{
intro h J;have F:=cX.mem_antidiagonal.mp J;have S:∀c,h.1 c<=B:=λc=>by have u:=au (λj:Fin m→₀ℕ=>j c) F;simp only[dq,hz] at u;have:=O c;omega
have ab:∀c,h.2 c<=B:=λc=>by have u:=au (λj:Fin m→₀ℕ=>j c) F;simp only[dq,hz] at u;have:=O c;omega
have ak:h.2=ax.symm (λc=>h.2 c):=by ext c;simp
rw[ak,Z (λc=>h.2 c) ab,bt];refine cE (λD _=>i3 D a (λc=>⟨h.1 c,kI (S c)⟩)) ?_ ?_ ?_ ?_
{
intro D ag;obtain⟨A,z⟩:=(ad.mp ag).2;refine ad.mpr ⟨aB _,?_,?_,?_⟩
{intro d n c;have o:d≠a:=λk=>n (k ▸ cD a i);have aq:d ∉ i:=λk=>n (ew k);rw[fY o];exact A d aq c}
{
intro c;rw[ce x,mq];have N:∑d∈i,(i3 D a (λW=>⟨h.1 W,kI (S W)⟩) d c).val=∑d∈i,(D d c).val:=aH rfl λd n=>by rw[fY (λk=>by rw[k] at n;exact x n)]
rw[N,z c];simpa using au (λj:Fin m→₀ℕ=>j c) F}
{intro c;simp}}
{
intro aD am aE aA ar;funext d c;by_cases o:d=a
{subst d;exact Fin.ext (((ad.mp am).2.1 a x c).trans ((ad.mp aA).2.1 a x c).symm)}
{have:=ao (ao ar d) c;rwa[fY o,fY o] at this}}
{
intro e E;obtain⟨A,z,V⟩:=(ad.mp E).2;refine⟨i3 e a (λ_=>0),ad.mpr ⟨aB _,?_,?_⟩,?_⟩
{
intro d n c;by_cases o:d=a
{subst o;simp}
{rw[fY o];exact A d (by simp[o,n]) c}}
{
intro c;have N:∑d∈i,(i3 e a (λ_=>0) d c).val=∑d∈i,(e d c).val:=aH rfl λd n=>by rw[fY (λk=>by rw[k] at n;exact x n)]
rw[N];have u:=z c;rw[ce x,V c] at u;have Q:h.1 c+h.2 c=y c:=by simpa using au (λj:Fin m→₀ℕ=>j c) F
omega}
{
funext d c;by_cases o:d=a
{subst o;exact Fin.ext (by simp[V c])}
{simp[fY o]}}}
{
intro D _;rw[ep x,mq];have u:ax.symm (λc=>h.1 c)=h.1:=by ext c;simp
simp only[u];congr 1;refine dZ rfl λd n=>by rw[fY (λk=>by rw[k] at n;exact x n)]}}
rw[aH rfl az,<-Finset.sum_biUnion]
{
congr 1;ext e;simp only[fm,ad,aB,dl];constructor
{rintro⟨h,_,A,z,_⟩;exact⟨A,z⟩}
{rintro⟨A,z⟩;let L:Fin m→₀ℕ:=ax.symm (λc=>(e a c).val);let P:Fin m→₀ℕ:=ax.symm (λc=>∑d∈i,(e d c).val);refine⟨(L,P),?_,A,z,λc=>by simp[L]⟩;rw[cX.mem_antidiagonal];ext c;have:=z c;rw[ce x] at this;simpa[L,P] using this}}
{
intro h J U ay aC;dsimp[Function.onFun];rw[iQ];intro e al ai;apply aC;have u:h.1=U.1:=by ext c;rw[<-(ad.mp al).2.2.2 c,(ad.mp ai).2.2.2 c]
have Q:h.2=U.2:=by have Y:=cX.mem_antidiagonal.mp J;have ap:=cX.mem_antidiagonal.mp ay;ext c;have T:=au (λj:Fin m→₀ℕ=>j c) Y;have ah:=au (λj:Fin m→₀ℕ=>j c) ap;simp only[dq] at T ah;rw[u] at T;omega
exact Prod.ext u Q}}}
lemma lz {i m n:ℕ} (B:d5 (Fin i) (Fin m) ℤ) (s:Fin m->ℕ) (a4:∑c:Fin m,s c=i*n):((∏c:Fin m,(s c).factorial:ℕ):ℤ)*coeff (ax.symm s) (∏d:Fin i,(∑c:Fin m,C (B d c)*X c)^n)=(((n.factorial)^i:ℕ):ℤ)*coeff (ax.symm λ_:Fin i=>n) (∏c:Fin m,(∑d:Fin i,C (B d c)*X d)^(s c)):=by{
have U:∀{e:Type} [cR e] [DecidableEq e] (a:e->ℤ) (o:ℕ) (h:e->ℕ),(∏c:e,(h c).factorial)*coeff (ax.symm h) ((∑c:e,C (a c)*X c:ac e ℤ)^o)=if ∑c:e,h c=o then (o.factorial:ℤ)*∏c:e,a c^h c else 0:=by{
intro e _ _ a o
induction o with
| zero=>{
intro h;by_cases ab:h=0
{
subst ab;have H:ax.symm (0:e->ℕ)=0:=by ext c;simp
simp[H,coeff_one]}
{
have ai:∑c:e,h c≠0:=by{intro aC;apply ab;ext c;exact j7.mp aC c (aB c)}
have aq:(0:e→₀ℕ)≠ax.symm h:=by intro aA;apply ab;ext c;simpa using (au (λQ:e→₀ℕ=>Q c) aA).symm
simp[ai,coeff_one,aq,Ne.symm aq]}}
| succ o ar=>{
intro h;rw[dH,show (∑c:e,C (a c)*X c:ac e ℤ)^o*(∑c:e,C (a c)*X c)=(∑c:e,C (a c)*X c)*(∑c:e,C (a c)*X c)^o by ring,fP];have aQ:∑j∈cX.antidiagonal (ax.symm h),coeff j.1 (∑c:e,C (a c)*X c)*coeff j.2 ((∑c:e,C (a c)*X c)^o)=∑r:e,if 1<=h r then a r*coeff (ax.symm ((h-Z r 1:e->ℕ))) ((∑c:e,C (a c)*X c)^o) else 0:=by{
have W:∀j:(e→₀ℕ)×(e→₀ℕ),coeff j.1 (∑c:e,C (a c)*X c)=∑r:e,if j.1=bn r 1 then a r else 0:=λj=>by{
rw[fQ];exact aH rfl λr _=>by{
rw[c7,coeff_X];by_cases x:j.1=bn r 1
{rw[aw x.symm,aw x,ci]}
{rw[al (Ne.symm x),al x,ag]}}}
simp_rw [W,fK];rw[dM];refine aH rfl λr _=>?_
by_cases D:1<=h r
{
rw[aw D];let J:(e→₀ℕ)×(e→₀ℕ):=(bn r 1,ax.symm ((h-Z r 1:e->ℕ)));have aO:J∈cX.antidiagonal (ax.symm h):=by{
rw[cX.mem_antidiagonal];ext c;by_cases F:c=r
{subst F;simp[J];omega}
{simp[J,cs F,b8 F]}}
rw[cw J]
{simp[J]}
{
intro j z ai
by_cases M:j.1=bn r 1
{
exfalso;apply ai;apply Prod.ext M;have ah:=cX.mem_antidiagonal.mp z;ext c;have:=au (λQ:e→₀ℕ=>Q c) ah;rw[M] at this
by_cases F:c=r
{subst F;simp[J] at this ⊢;omega}
{simp[J,cs F,b8 F] at this ⊢;exact this}}
{simp[M]}}
{intro am;exact(am aO).elim}}
{
rw[al D];refine bo λj z=>?_
by_cases M:j.1=bn r 1
{exfalso;have ah:=cX.mem_antidiagonal.mp z;have:=au (λQ:e→₀ℕ=>Q r) ah;rw[M] at this;simp at this;omega}
{simp[M]}}}
rw[aQ,bt]
by_cases ak:∑c:e,h c=o+1
{
rw[aw ak];have aE:∀r:e,(∏c:e,((h c).factorial:ℤ))*(if 1<=h r then a r*coeff (ax.symm ((h-Z r 1:e->ℕ))) ((∑c:e,C (a c)*X c)^o) else 0)=(h r:ℤ)*((o.factorial:ℤ)*∏c:e,a c^h c):=λr=>by{
by_cases D:1<=h r
{
rw[aw D];have aX:(∏c:e,((h c).factorial:ℤ))=(h r:ℤ)*∏c:e,((((h-Z r 1:e->ℕ) c)).factorial:ℤ):=by{
rw[<-iJ af _ (aB r),<-iJ af _ (aB r)];have aG:(h r).factorial=h r*(h r-1).factorial:=by{
cases a3:h r with
| zero=>omega
| succ t=>simp[no]}
have P:∏j∈af.erase r,((((h-Z r 1:e->ℕ)) j).factorial:ℤ)=∏j∈af.erase r,((h j).factorial:ℤ):=dZ rfl λj z=>by simp[b8 (a2.mp z).1]
rw[show ((h-Z r 1:e->ℕ)) r=h r-1 by simp,P,aG];push_cast;ring}
have V:∑c:e,((h-Z r 1:e->ℕ) c)=o:=by{
have x:=g4 af h (aB r);have E:=g4 af ((h-Z r 1:e->ℕ)) (aB r);have aR:((h-Z r 1:e->ℕ)) r=h r-1:=by simp
have P:∑j∈af.erase r,((h-Z r 1:e->ℕ)) j=∑j∈af.erase r,h j:=aH rfl λj z=>by simp[b8 (a2.mp z).1]
omega}
have aY:a r*∏c:e,a c^(((h-Z r 1:e->ℕ) c))=∏c:e,a c^h c:=by{
rw[<-iJ af _ (aB r),<-iJ af _ (aB r)];have P:∏j∈af.erase r,a j^(((h-Z r 1:e->ℕ)) j)=∏j∈af.erase r,a j^h j:=dZ rfl λj z=>by simp[b8 (a2.mp z).1]
rw[show ((h-Z r 1:e->ℕ)) r=h r-1 by simp,P,<-bk,
 <-pow_succ',show h r-1+1=h r by omega]}
have O:=ar ((h-Z r 1:e->ℕ));rw[aw V] at O;have az:(∏c:e,((((h-Z r 1:e->ℕ) c)).factorial:ℤ))=((∏c:e,(((h-Z r 1:e->ℕ) c)).factorial:ℕ):ℤ):=by push_cast;rfl
rw[aX,az,bk (h r:ℤ),jn _ (a r),O]
calc (h r:ℤ)*(a r*((o.factorial:ℤ)*∏c,a c^((h-Z r 1:e->ℕ) c)))
_=(h r:ℤ)*((o.factorial:ℤ)*(a r*∏c,a c^((h-Z r 1:e->ℕ) c))):=by ring
_=_:=by rw[aY]}
{rw[al D,show h r=0 by omega];simp}}
have aI:∑r:e,(∏c:e,((h c).factorial:ℤ))*(if 1<=h r then a r*coeff (ax.symm ((h-Z r 1:e->ℕ))) ((∑c:e,C (a c)*X c)^o) else 0)=∑r:e,(h r:ℤ)*((o.factorial:ℤ)*∏c:e,a c^h c):=aH rfl λr _=>aE r;rw[show (∏c:e,(h c).factorial:ℕ)=(∏c:e,(h c).factorial:ℕ) from rfl];push_cast [nQ];rw[aI,<-fK,<-nU,ak,no];push_cast;ring}
{
rw[al ak];refine bo λr _=>?_
by_cases D:1<=h r
{
rw[aw D];have V:∑c:e,((h-Z r 1:e->ℕ) c)≠o:=by{
have x:=g4 af h (aB r);have E:=g4 af ((h-Z r 1:e->ℕ)) (aB r);have P:∑j∈af.erase r,((h-Z r 1:e->ℕ)) j=∑j∈af.erase r,h j:=aH rfl λj z=>by simp[b8 (a2.mp z).1]
have aR:((h-Z r 1:e->ℕ)) r=h r-1:=by simp
omega}
have O:=ar ((h-Z r 1:e->ℕ));rw[al V] at O;have a0:(∏c:e,(((h-Z r 1:e->ℕ) c)).factorial:ℕ)≠0:=hL.mpr λc _=>iR _;have aU:coeff (ax.symm ((h-Z r 1:e->ℕ))) ((∑c:e,C (a c)*X c)^o)=0:=(gQ.mp O).resolve_left (i4.mpr a0);rw[aU,ag,ag]}
{rw[al D,ag]}}}}
let G:ℕ:=n+∑c:Fin m,s c;have ay:∀c,s c<=G:=λc=>bM (dA (λ_ _=>ch _) (aB c)) (Nat.le_add_left _ _);have aD:n<=G:=ny _ _;let Y:=af.filter λk:Fin i->Fin m->Fin (G+1)=>
 (∀d,∑c:Fin m,(k d c).val=n)/\(∀c,∑d:Fin i,(k d c).val=s c)
have W:coeff (ax.symm s) (∏d:Fin i,(∑c:Fin m,C (B d c)*X c)^n)=∑k∈Y,∏d:Fin i,coeff (ax.symm λc=>(k d c).val) ((∑c:Fin m,C (B d c)*X c:ac (Fin m) ℤ)^n):=by{
have H:=j0 (B:=G) (λd=>(∑c:Fin m,C (B d c)*X c:ac (Fin m) ℤ)^n) af s ay;simp only[aB,f4,IsEmpty.forall_iff,forall_const,implies_true,dl] at H;rw[H];symm;refine iX (λk A=>ad.mpr ⟨aB _,(ad.mp A).2.2⟩) ?_;intro k A T;simp only[Y,ad,aB,dl,not_and] at A T;have aZ:∃d:Fin i,∑c:Fin m,(k d c).val≠n:=by by_contra S;push Not at S;exact T S A
obtain⟨d,aM⟩:=aZ;refine g6 (aB d) ?_;have y:=U (B d) n (λc=>(k d c).val);rw[al aM] at y;exact(gQ.mp y).resolve_left (i4.mpr (hL.mpr λ_ _=>iR _))}
have aN:coeff (ax.symm λ_:Fin i=>n) (∏c:Fin m,(∑d:Fin i,C (B d c)*X d)^(s c))=∑k∈Y,∏c:Fin m,coeff (ax.symm λd=>(k d c).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)):=by{
have H:=j0 (B:=G) (λc=>(∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)) af (λ_=>n) (λ_=>aD);simp only[aB,f4,IsEmpty.forall_iff,forall_const,implies_true,dl] at H;rw[H];let ap:=af.filter λu:Fin m->Fin i->Fin (G+1)=>
 (∀c,∑d:Fin i,(u c d).val=s c)/\(∀d,∑c:Fin m,(u c d).val=n)
have aJ:∑u∈af.filter (λu:Fin m->Fin i->Fin (G+1)=>∀d,∑c:Fin m,(u c d).val=n),∏c:Fin m,coeff (ax.symm λd=>(u c d).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c))=∑u∈ap,∏c:Fin m,coeff (ax.symm λd=>(u c d).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)):=by{
symm;refine iX (λu N=>ad.mpr ⟨aB _,(ad.mp N).2.2⟩) ?_;intro u N T;simp only[ap,ad,aB,dl,not_and] at N T;have aS:∃c:Fin m,∑d:Fin i,(u c d).val≠s c:=by by_contra S;push Not at S;exact T S N
obtain⟨c,aF⟩:=aS;refine g6 (aB c) ?_;have y:=U (λd=>B d c) (s c) (λd=>(u c d).val);rw[al aF] at y;exact(gQ.mp y).resolve_left (i4.mpr (hL.mpr λ_ _=>iR _))}
rw[aJ];refine cE (λu _ d c=>u c d) ?_ ?_ ?_ ?_
{intro u N;obtain⟨x,E⟩:=(ad.mp N).2;exact ad.mpr ⟨aB _,E,x⟩}
{intro a5 _ a1 _ am;funext c d;exact ao (ao am d) c}
{intro k A;obtain⟨x,E⟩:=(ad.mp A).2;exact⟨λc d=>k d c,ad.mpr ⟨aB _,E,x⟩,rfl⟩}
{intro _ _;rfl}}
rw[W,aN];apply Int.cast_injective (α:=ℚ);simp only[jl,nz,Int.cast_sum,bt];refine aH rfl λk A=>?_;obtain⟨aL,aT⟩:=(ad.mp A).2;let L:ℚ:=∏d:Fin i,∏c:Fin m,((k d c).val.factorial:ℚ);have aK:L≠0:=hL.mpr λd _=>
 hL.mpr λc _=>i4.mpr (iR _)
have x:L*(∏d:Fin i,((coeff (ax.symm λc=>(k d c).val) ((∑c:Fin m,C (B d c)*X c:ac (Fin m) ℤ)^n):ℤ):ℚ))=((n.factorial^i:ℕ):ℚ)*∏d:Fin i,∏c:Fin m,(B d c:ℚ)^(k d c).val:=by{
simp only[L,<-iE]
calc ∏d:Fin i,(∏c:Fin m,((k d c).val.factorial:ℚ))*((coeff (ax.symm λc=>(k d c).val) ((∑c:Fin m,C (B d c)*X c:ac (Fin m) ℤ)^n):ℤ):ℚ)
 = ∏d:Fin i,((n.factorial:ℚ)*∏c:Fin m,(B d c:ℚ)^(k d c).val):=dZ rfl λd _=>by have y:=au (λj:ℤ=>(j:ℚ)) (U (B d) n (λc=>(k d c).val));rw[aw (aL d)] at y;simpa[k1,nX,jl] using y
_=_:=by rw[iE,m5,Finset.card_fin];push_cast;rfl}
have E:L*(∏c:Fin m,((coeff (ax.symm λd=>(k d c).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)):ℤ):ℚ))=((∏c:Fin m,(s c).factorial:ℕ):ℚ)*∏d:Fin i,∏c:Fin m,(B d c:ℚ)^(k d c).val:=by{
have av:L=∏c:Fin m,∏d:Fin i,((k d c).val.factorial:ℚ):=ni;have aP:(∏d:Fin i,∏c:Fin m,(B d c:ℚ)^(k d c).val)=∏c:Fin m,∏d:Fin i,(B d c:ℚ)^(k d c).val:=ni;rw[av,aP,<-iE]
calc ∏c:Fin m,(∏d:Fin i,((k d c).val.factorial:ℚ))*((coeff (ax.symm λd=>(k d c).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)):ℤ):ℚ)
 = ∏c:Fin m,(((s c).factorial:ℚ)*∏d:Fin i,(B d c:ℚ)^(k d c).val):=dZ rfl λc _=>by have y:=au (λj:ℤ=>(j:ℚ)) (U (λd=>B d c) (s c) (λd=>(k d c).val));rw[aw (aT c)] at y;simpa[k1,nX,jl] using y
_=_:=by rw[iE];push_cast;rfl}
have aW:L*(((∏c:Fin m,(s c).factorial:ℕ):ℚ)*∏d:Fin i,((coeff (ax.symm λc=>(k d c).val) ((∑c:Fin m,C (B d c)*X c:ac (Fin m) ℤ)^n):ℤ):ℚ))=L*(((n.factorial^i:ℕ):ℚ)*∏c:Fin m,((coeff (ax.symm λd=>(k d c).val) ((∑d:Fin i,C (B d c)*X d:ac (Fin i) ℤ)^(s c)):ℤ):ℚ)):=by linear_combination ((∏c:Fin m,(s c).factorial:ℕ):ℚ)*x-((n.factorial^i:ℕ):ℚ)*E
have aV:=mul_left_cancel₀ aK aW;simpa only[k1] using aV}
lemma jX {p:ℕ} [cV (cH p)] (b4:5<=p) (bd:∀(c:ℕ) (y:ae (u (g p) c)),(∀j∈y,j≠0)->ak y=0->∃s:Fin y.length->ℕ,(∀h,s h<=p-2)/\∑h,s h=c*(p-1)/\coeff (ax.symm λ_:Fin c=>p-1) (∏h:Fin y.length,(V (y.get h))^(s h))≠0)
 {c:ℕ} (o:d5 (Fin c) (Fin c) (g p)) (aN:IsUnit o.det) (a b:Fin c->g p):
 ∃F:Fin c->g p,(∀h,F h≠a h)/\(∀h,o.mulVec F h≠b h):=by{
classical
have aG:cH p:=Fact.out;let x:d5 (Fin c) (Fin (c+c)) (g p):=λd h=>
 if G:h.val<c then -o d ⟨h.val,G⟩
 else (1:d5 (Fin c) (Fin c) (g p)) d ⟨h.val-c,by omega⟩
let y:ae (u (g p) c):=ff λh:Fin (c+c)=>λd:Fin c=>x d h;have ap:y.length=c+c:=kK;have be:∀j∈y,j≠0:=by{
intro j bn E;obtain⟨h,rfl⟩:=List.mem_ofFn.mp bn
by_cases G:h.val<c
{
have aS:∀d,o d ⟨h.val,G⟩=0:=λd=>eU.mp (by{have:=ao E d;simpa[x,hu G] using this})
exact aN.ne_zero (Matrix.det_eq_zero_of_column_eq_zero ⟨h.val,G⟩ aS)}
{have:=ao E ⟨h.val-c,by omega⟩;simp[x,jz G] at this}}
have a7:ak y=0:=by{
have aD:ak y<=0:=by{
rw[c2];intro A;have aF:∀(H:Fin c->u (g p) c),LinearIndependent (g p) H->c-U (g p) A<=((ff H).filter (λj=>decide (j ∉ A))).length:=by{
intro H bx;have cd:((ff H).filter (λj=>decide (j∈A))).length<=U (g p) A:=by{
let n:an (Fin c):=af.filter λh=>H h∈A;have aR:((ff H).filter (λj=>decide (j∈A))).length=n.card:=by rw[List.ofFn_eq_map,List.filter_map,h6];have bA:=(List.nodup_finRange c).filter (λh=>decide (H h∈A));change (nT (λh=>decide (H h∈A)) (List.finRange c)).length=n.card;rw[<-lY bA];congr 1;ext h;simp[n]
have bV:LinearIndependent (g p) (λh:n=>(⟨H h.1,(ad.mp h.2).2⟩:A)):=LinearIndependent.of_comp A.subtype (bx.comp Subtype.val mr);rw[aR,<-Fintype.card_coe n];exact bV.fintype_card_le_finrank}
have b9:((ff H).filter (λj=>decide (j∈A))).length+((ff H).filter (λj=>decide (j ∉ A))).length=c:=by{
have a0:∀Z:ae (u (g p) c),(Z.filter (λj=>decide (j∈A))).length+(Z.filter (λj=>decide (j ∉ A))).length=Z.length:=by{
intro Z;induction Z with
| nil=>simp
| cons a t ca=>{
by_cases ab:a∈A
{rw[mu (by simp[ab]),mv (by simp[ab])];simp only[ct];omega}
{rw[mv (by simp[ab]),mu (by simp[ab])];simp only[ct];omega}}}
simpa[kK] using a0 (ff H)}
omega}
have bl:LinearIndependent (g p) (λS:Fin c=>λd:Fin c=>-o d S):=by{
rw[eD];intro L W;have P:o.mulVec L=0:=by ext d;have:=ao W d;simp only[aJ,bi,du,gi,eE,aM,eU] at this;simpa[h8,dotProduct,bz] using this
have bQ:L=0:=by have:=au (o⁻¹.mulVec) P;rwa[Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul o aN,Matrix.one_mulVec,Matrix.mulVec_zero] at this
intro h;exact ao bQ h}
have bR:LinearIndependent (g p) (λY:Fin c=>λd:Fin c=>(1:d5 (Fin c) (Fin c) (g p)) d Y):=by rw[eD];intro L W h;have:=ao W h;simpa[nl] using this
have bJ:y=ff (λS:Fin c=>λd:Fin c=>-o d S)++ff (λY:Fin c=>λd:Fin c=>(1:d5 (Fin c) (Fin c) (g p)) d Y):=by{
apply List.ext_getElem (by simp[y]);intro az cc b6;simp only[y,kH,x]
by_cases am:az<c
{rw[mn (by simp[am]),kH];ext d;simp[hu am]}
{rw[mb (by simp;omega),kH];ext d;simp only[jz am];exact au (λF=>(1:d5 (Fin c) (Fin c) (g p)) d F) (Fin.ext (by simp[kK]))}}
have ck:z y A=((ff (λS:Fin c=>λd:Fin c=>-o d S)).filter (λj=>decide (j ∉ A))).length+((ff (λY:Fin c=>λd:Fin c=>(1:d5 (Fin c) (Fin c) (g p)) d Y)).filter (λj=>decide (j ∉ A))).length:=by rw[bJ,bB];rfl
have M:=aF _ bl;have b7:=aF _ bR;omega}
exact iK aD}
obtain⟨aE,aU,bh,bw⟩:=bd c y be a7;let s:Fin (c+c)->ℕ:=λh=>aE (finCongr ap.symm h);have aO:∀h,s h<=p-2:=λh=>aU _;have aw:∑h:Fin (c+c),s h=c*(p-1):=by rw[<-bh];exact Fintype.sum_equiv (finCongr ap.symm) _ _ (λ_=>rfl)
let T:d5 (Fin c) (Fin (c+c)) ℤ:=λd h=>(x d h).val;have aK:∀d h,((T d h:ℤ):g p)=x d h:=λd h=>by simp[T]
have ah:=au (λF:ℤ=>(F:g p)) (lz T s aw);have cn:((∏h:Fin (c+c),(s h).factorial:ℕ):g p)≠0:=by intro E;rw[nQ,Finset.prod_eq_zero_iff] at E;obtain⟨h,_,bq⟩:=E;have bs:=(gs _ p).mp bq;have:=(aG.dvd_factorial).mp bs;have:=aO h;omega
have aZ:((((p-1).factorial)^c:ℕ):g p)≠0:=by rw[Nat.cast_pow];refine fe _ ?_;intro E;have:=(aG.dvd_factorial).mp ((gs _ p).mp E);omega
have aY:coeff (ax.symm λ_:Fin c=>p-1) (∏h:Fin (c+c),(∑d:Fin c,C (x d h)*X d)^(s h))≠0:=by{
have a9:(∏h:Fin (c+c),(∑d:Fin c,C (x d h)*X d)^(s h))=(∏h:Fin y.length,(V (y.get h))^(aE h)):=by refine(Fintype.prod_equiv (finCongr ap.symm) _ _ λh=>?_);simp[s,y,V]
rw[a9];exact bw}
have a3:coeff (ax.symm s) (∏d:Fin c,(∑h:Fin (c+c),C (x d h)*X h)^(p-1))≠0:=by{
have bW:∀(O:ac (Fin (c+c)) ℤ) (m:Fin (c+c)→₀ℕ),((coeff m O:ℤ):g p)=coeff m (iU (i9 (g p)) O):=λO m=>by rw[lQ];rfl
have bG:∀(O:ac (Fin c) ℤ) (m:Fin c→₀ℕ),((coeff m O:ℤ):g p)=coeff m (iU (i9 (g p)) O):=λO m=>by rw[lQ];rfl
simp only[jl,nz,bW,bG] at ah;have aT:iU (i9 (g p)) (∏d:Fin c,(∑h:Fin (c+c),C (T d h)*X h)^(p-1))=∏d:Fin c,(∑h:Fin (c+c),C (x d h)*X h)^(p-1):=by rw[eM];refine dZ rfl λd _=>?_;rw[de,bN];refine au (.^_) (aH rfl λh _=>?_);rw[aL,l7,l8,eq_intCast,aK]
have aQ:iU (i9 (g p)) (∏h:Fin (c+c),(∑d:Fin c,C (T d h)*X d)^(s h))=∏h:Fin (c+c),(∑d:Fin c,C (x d h)*X d)^(s h):=by rw[eM];refine dZ rfl λh _=>?_;rw[de,bN];refine au (.^_) (aH rfl λd _=>?_);rw[aL,l7,l8,eq_intCast,aK]
rw[aT,aQ] at ah;intro E;rw[E,ag] at ah;exact ij aZ aY ah.symm}
let k:Fin c->g p:=o.mulVec a-b;let i:Fin c->ac (Fin (c+c)) (g p):=λd=>∑h:Fin (c+c),C (x d h)*X h;let Q:ac (Fin (c+c)) (g p):=∏d:Fin c,(1-(i d-C (k d))^(p-1));let aq:ac (Fin (c+c)) (g p):=∏d:Fin c,(-(i d^(p-1)));have ce:Q.totalDegree<=c*(p-1):=by{
have bC:∀n:an (Fin c),(∏d∈n,(1-(i d-C (k d))^(p-1))).totalDegree<=n.card*(p-1):=λn=>by{
induction n using b3 with
| empty=>simp
| insert d n N aC=>{
rw[ep N,dJ N];have M:(1-(i d-C (k d))^(p-1)).totalDegree<=p-1:=by{
refine bM (gl _ _) (max_le (by simp) ?_);have b1:(i d-C (k d)).totalDegree<=1:=by{refine bM (gl _ _) (max_le ?_ (by simp));rw[g0];exact ee λm P=>by have:=bZ (x d) (ar.mp P);simpa[bf,fr] using dP this}
exact bM (jM _ _) (by nlinarith)}
exact bM (gm _ _) (by nlinarith)}}
simpa using bC af}
have a1:coeff (ax.symm s) Q=coeff (ax.symm s) aq:=by{
have bv:∀(n:an (Fin c)) (m:Fin (c+c)→₀ℕ),m.sum (λ_ e=>e)=n.card*(p-1)->coeff m (∏d∈n,(1-(i d-C (k d))^(p-1)))=coeff m (∏d∈n,(-(i d^(p-1)))):=by{
intro n;induction n using b3 with
| empty=>intro _ _;simp
| insert d n N aC=>{
intro m P;rw[ep N,ep N];have aV:∀L:ac (Fin (c+c)) (g p),L=(1-(i d-C (k d))^(p-1))-(-(i d^(p-1)))->L.totalDegree<p-1:=by{
intro L W;subst W;have aX:(1-(i d-C (k d))^(p-1))-(-(i d^(p-1)))=1-∑t∈hp (p-1),(i d)^t*(-C (k d))^(p-1-t)*((p-1).choose t:ac (Fin (c+c)) (g p)):=by have:=add_pow (i d) (-C (k d)) (p-1);rw[dN (i d),this,Finset.sum_range_succ];simp;ring
rw[aX];refine ia (gl _ _) (max_lt (by simp;omega) ?_);have b8:(∑t∈hp (p-1),(i d)^t*(-C (k d))^(p-1-t)*((p-1).choose t:ac (Fin (c+c)) (g p))).totalDegree<=p-2:=by{
refine bM (MvPolynomial.totalDegree_finsetSum _ _) (ee λt bk=>?_);have cg:t<p-1:=ea.mp bk;have b5:(i d).totalDegree<=1:=by{rw[g0];exact ee λaz aA=>by have:=bZ (x d) (ar.mp aA);simpa[bf,fr] using dP this}
have cb:((i d)^t).totalDegree<=t:=bM (jM _ _) (by nlinarith);have br:((-C (k d))^(p-1-t):ac (Fin (c+c)) (g p)).totalDegree=0:=by rw[<-dS,<-de,lJ]
have M:((i d)^t*(-C (k d))^(p-1-t)).totalDegree<=t:=bM (gm _ _) (by rw[br];omega);have bL:(((p-1).choose t:ac (Fin (c+c)) (g p))).totalDegree=0:=by{
rw[show ((p-1).choose t:ac (Fin (c+c)) (g p))=C (((p-1).choose t:g p)) by simp,
 lJ]}
exact bM (gm _ _) (by rw[bL];omega)}
omega}
have cm:(∏D∈n,(1-(i D-C (k D))^(p-1))).totalDegree<=n.card*(p-1):=by{
clear P aC m N;induction n using b3 with
| empty=>simp
| insert F ch aI ci=>{
rw[ep aI,dJ aI];have bU:(i F).totalDegree<=1:=by{rw[g0];exact ee λaz aA=>by have:=bZ (x F) (ar.mp aA);simpa[bf,fr] using dP this}
have cj:(i F-C (k F)).totalDegree<=1:=bM (gl _ _) (max_le bU (by simp));have M:(1-(i F-C (k F))^(p-1)).totalDegree<=p-1:=bM (gl _ _) (max_le (by simp)
 (bM (jM _ _) (by nlinarith)))
exact bM (gm _ _) (by nlinarith)}}
have bo:coeff m (((1-(i d-C (k d))^(p-1))-(-(i d^(p-1))))*∏D∈n,(1-(i D-C (k D))^(p-1)))=0:=by by_contra al;have aD:m.sum (λ_ e=>e)<=((1-(i d-C (k d))^(p-1) - -i d^(p-1))*∏D∈n,(1-(i D-C (k D))^(p-1))).totalDegree:=ed (f:=λL=>L.sum (λ_ e=>e)) (ar.mpr al);have cl:=gm (1-(i d-C (k d))^(p-1) - -i d^(p-1)) (∏D∈n,(1-(i D-C (k D))^(p-1)));have b0:=aV _ rfl;rw[dJ N] at P;nlinarith
have M:coeff m ((1-(i d-C (k d))^(p-1))*∏D∈n,(1-(i D-C (k D))^(p-1)))=coeff m ((-(i d^(p-1)))*∏D∈n,(1-(i D-C (k D))^(p-1))):=jt.mp (by rw[<-coeff_sub,<-sub_mul];exact bo);rw[M,fP,fP];refine aH rfl λav bI=>?_
by_cases ai:coeff av.1 (-(i d^(p-1)))=0
{simp[ai]}
{
have bP:(i d^(p-1)).IsHomogeneous (p-1):=by{have M:=(bZ (x d)).pow (p-1);rw[bK] at M;exact M}
have cf:av.1.sum (λ_ e=>e)=p-1:=by have:=bP (by rw[coeff_neg] at ai;exact neg_ne_zero.mp ai);simpa[bf,fr] using this
have a6:=au (λL:Fin (c+c)→₀ℕ=>L.sum (λ_ e=>e)) (cX.mem_antidiagonal.mp bI);rw[j3 (λ_=>rfl) (λ_ _ _=>rfl),P,dJ N] at a6;rw[aC av.2 (by nlinarith)]}}}
exact bv af _ (by simpa[bp,aw])}
have bS:aq=(-1:ac (Fin (c+c)) (g p))^c*∏d:Fin c,i d^(p-1):=by simp[aq,Finset.prod_neg]
have bt:coeff (ax.symm s) Q≠0:=by rw[a1,bS,show (-1:ac (Fin (c+c)) (g p))^c=C ((-1:g p)^c) by simp,c7];exact ij (fe _ (neg_ne_zero.mpr one_ne_zero)) a3
let aP:Fin (c+c)->an (g p):=λ_=>af.erase 0;have bY:∀h,(aP h).card=p-1:=λ_=>by rw[cS (aB _),Finset.card_univ,k8]
obtain⟨R,bc,a8,bD⟩:=j5 (λ_:Fin (c+c)=>p-1) (λ_=>by omega) (λ_=>Polynomial.C 1) (λ_=>by simp;omega) Q;have ba:coeff (ax.symm s) R≠0:=by{
rw[bD _ (by{
have b2:(ax.symm s).sum (λ_ e=>e)=c*(p-1):=by simpa[bp] using aw
omega}) (λh=>by simp;have:=aO h;omega)]
exact bt}
have bg:R≠0:=λE=>ba (by simp[E]);obtain⟨J,ay,bX⟩:=jB aP R bg (λh=>by rw[bY h];exact bc h);have bH:eval J Q≠0:=by{rw[<-a8 J λh=>by have a4:J h≠0:=(a2.mp (ay h)).1;simpa using lW a4];exact bX}
have bT:∀d:Fin c,eval J (i d)=k d:=by intro d;by_contra al;have bE:(eval J (i d)-k d)^(p-1)=1:=lW (sub_ne_zero.mpr al);apply bH;simp only[Q,eM];exact g6 (aB d) (by simp[bE])
let j:Fin c->g p:=λh=>J (fs c h);let v:Fin c->g p:=λh=>J (gf c h);refine⟨a+j,λh E=>(a2.mp (ay (fs c h))).1 (by simpa[j] using add_eq_left.mp E),λd E=>(a2.mp (ay (gf c d))).1 ?_⟩;have G:=bT d;have bF:eval J (i d)=-(o.mulVec j d)+v d:=by{
rw[show eval J (i d)=∑h:Fin (c+c),x d h*J h by simp[i],Fin.sum_univ_add];dsimp[x];have aW:∑h:Fin c,(if G:(fs c h).val<c then -o d ⟨(fs c h).val,G⟩ else (1:d5 (Fin c) (Fin c) (g p)) d ⟨(fs c h).val-c,by omega⟩)*J (fs c h)=-(o.mulVec j d):=by simp only[nI,Fin.is_lt,↓reduceDIte,il,eE,h8,dotProduct,j]
have a5:∑h:Fin c,(if G:(gf c h).val<c then -o d ⟨(gf c h).val,G⟩ else (1:d5 (Fin c) (Fin c) (g p)) d ⟨(gf c h).val-c,by omega⟩)*J (gf c h)=v d:=by{
simp only[nL,show∀h:Fin c,¬(c+h.val<c) from λh=>by omega,↓reduceDIte,
 hO,Fin.eta,nl,v,ite_mul,bK,cq,
 Finset.sum_ite_eq,aB,↓reduceIte]}
simp only[nI,nL,Fin.is_lt,show∀h:Fin c,¬(c+h.val<c) from λh=>by omega,↓reduceDIte,il,eE,h8,hO,Fin.eta,nl,v,ite_mul,bK,cq,Finset.sum_ite_eq,aB,↓reduceIte,dotProduct,j]}
rw[bF] at G;have bu:o.mulVec (a+j) d=o.mulVec a d+o.mulVec j d:=by rw[Matrix.mulVec_add,bj]
have bO:k d=o.mulVec a d-b d:=rfl;have bm:v d=o.mulVec (a+j) d-b d:=by rw[bu];linear_combination G+bO
simpa[v,E] using bm}
lemma lx [cV (cH 5)] (Y:∀(p:ℕ) [cV (cH p)],7<=p->∀(e:ℕ) (E:ae (u (g p) e)),(∀A∈E,A≠0)->ak E=0->∃s:Fin E.length->ℕ,(∀c,s c<=p-2)/\∑c,s c=e*(p-1)/\coeff (ax.symm λ_:Fin e=>p-1) (∏c:Fin E.length,(V (E.get c))^(s c))≠0) (J:∀(e:ℕ) (E:ae (u l e)),(∀A∈E,A≠0)->ak E=0->∃s:Fin E.length->ℕ,(∀c,s c<=3)/\∑c,s c=e*4/\coeff (ax.symm λ_:Fin e=>4) (∏c:Fin E.length,(V (E.get c))^(s c))≠0) (d:Type) [bb d] [cR d] (ao:4<=fL d) (e:ℕ) (k:d5 (Fin e) (Fin e) d) (D:IsUnit k.det):∃x H:Fin e->d,(∀c,x c≠0)/\(∀c,H c≠0)/\k.mulVec x=H:=by{
let p:=ringChar d;have:CharP d p:=ringChar.charP d;have M:0<p:=np λQ=>by have:CharP d 0:=Q ▸ inferInstance;have:CharZero d:=CharP.charP_to_charZero d;exact(Set.toFinite (gS (Nat.cast:ℕ->d))).not_infinite (Set.infinite_range_of_injective Nat.cast_injective)
have:NeZero p:=⟨M.ne'⟩;have:cV (cH p):=CharP.char_is_prime_of_pos d p;have o:cH p:=Fact.out;have N:p<=fL d:=by{
calc p=fL (g p):=(k8 p).symm
_<=fL d:=Fintype.card_le_of_injective _ (k3 (dvd_refl p) d).injective}
by_cases G:p<fL d
{obtain⟨x,ai,W⟩:=lU o.pos G k D 0 0;exact⟨x,k.mulVec x,ai,W,rfl⟩}
{
have ad:fL d=p:=dk (eY.mp G) N;have af:5<=p:=by{
by_contra aq;have U:p=4:=by omega
rw[U] at o;exact absurd o (by decide)}
let h:g p ≃+*d:=RingEquiv.ofBijective (k3 (dvd_refl p) d) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(k3 (dvd_refl p) d).injective,by rw[k8,ad]⟩);let j:d5 (Fin e) (Fin e) (g p):=k.map h.symm;have F:IsUnit j.det:=by have L:h.symm k.det=j.det:=h.symm.toRingHom.map_det k;rw[<-L];exact D.map h.symm.toRingHom
have ag:∃i:Fin e->g p,(∀c,i c≠0)/\(∀c,j.mulVec i c≠0):=by{
by_cases P:p=5
{
have O:∀(n:ℕ) [cV n.Prime],n=5->∀(y:d5 (Fin e) (Fin e) (g n)),IsUnit y.det->∃i:Fin e->g n,(∀c,i c≠0)/\(∀c,y.mulVec i c≠0):=by{intro n _ ap y ab;subst n;exact jX (by decide) J y ab 0 0}
exact O p P j F}
{
have Z:7<=p:=by{
by_contra am;have S:p=6:=by omega
rw[S] at o;exact absurd o (by decide)}
exact jX af (Y p Z) j F 0 0}}
obtain⟨i,ah,T⟩:=ag;refine⟨λc=>h (i c),λc=>h (j.mulVec i c),λc z=>ah c (h.injective (by simpa using z)),λc z=>T c (h.injective (by simpa using z)),?_⟩;ext al;simp[h8,dotProduct,j,bN,aL]}}
section
variable {K:Type*} [aa K]
def be {r:ℕ} (f:ac (Fin (r+1)) K):ℕ:=f.support.sup (λm=>m (o r))
lemma iG {r c:ℕ} {f:ac (Fin (r+1)) K} (d:∀m∈f.support,m (o r)<=c):be f<=c:=ee d
lemma hn {r:ℕ}:be (0:ac (Fin (r+1)) K)=0:=by simp[be]
lemma jm {r:ℕ} (h:K):be (C h:ac (Fin (r+1)) K)<=0:=
 ee λm e=>by{
have d:=ar.mp e;rw[coeff_C] at d
by_cases c:0=m
{subst c;simp}
{simp[c] at d}}
lemma ki {r:ℕ} (f d:ac (Fin (r+1)) K):be (f+d)<=max (be f) (be d):=
 ee λm h=>by{
rcases dD.mp (eB h) with i | e
{exact bM (ed (f:=λc:Fin (r+1)→₀ℕ=>c (o r)) i) (le_max_left _ _)}
{exact bM (ed (f:=λc:Fin (r+1)→₀ℕ=>c (o r)) e) (le_max_right _ _)}}
lemma l4 {r:ℕ} (f:ac (Fin (r+1)) K):be (-f)<=be f:=
 ee λm c=>ed (f:=λd:Fin (r+1)→₀ℕ=>d (o r)) (by simpa[support_neg] using c)
lemma l5 {r e:ℕ} {d:Type*} (s:an d) (f:d->ac (Fin (r+1)) K) (h:∀c∈s,be (f c)<=e):be (∑c∈s,f c)<=e:=by{
classical
induction s using b3 with
| empty=>simp[hn]
| insert a t i k=>{
rw[ce i];exact bM (ki _ _) (max_le (h a (by simp)) (k λc j=>h c (by simp[j])))}}
lemma f6 {r:ℕ} (f d:ac (Fin (r+1)) K):be (f*d)<=be f+be d:=
 ee λm h=>by obtain⟨a,i,b,e,rfl⟩:=c9.mp (db f d h);exact h7 (ed (f:=λc:Fin (r+1)→₀ℕ=>c (o r)) i) (ed (f:=λc:Fin (r+1)→₀ℕ=>c (o r)) e)
lemma iP {r:ℕ} (c:K) (f:ac (Fin (r+1)) K):be (C c*f)<=be f:=
 bM (f6 _ _) (by have:=jm (r:=r) c;omega)
lemma lV {r:ℕ} (c:K) (f:ac (Fin (r+1)) K):be (c•f)<=be f:=by{rw[dt];exact iP c f}
lemma iW {r:ℕ} (f:ac (Fin (r+1)) K) (c:ℕ):be (f^c)<=c*be f:=by{
induction c with
| zero=>rw[ej,cq];simpa using jm (r:=r) (1:K)
| succ c d=>rw[dH];exact bM (f6 _ _) ((m8 d _).trans_eq (by ring))}
lemma lO {r:ℕ} {f:ac (Fin (r+1)) K} (e:be f<=0) (c:ℕ):be (f^c)<=0:=bM (iW f c) (by have d:be f=0:=iK e;simp[d])
lemma jO {r:ℕ} (c:ℕ):be (X (o r)^c:ac (Fin (r+1)) K)<=c:=by{
have h:be (X (o r):ac (Fin (r+1)) K)<=1:=ee λm e=>by{
have d:=ar.mp e;rw[coeff_X] at d;split_ifs at d with he
{rw[<-he];simp}
{exact(d rfl).elim}}
exact bM (iW _ c) (by nlinarith)}
lemma fX {r:ℕ} (f:ac (Fin r) K):be (a3 aP f)<=0:=
 ee λm c=>dP (cC f m c)
lemma j1 {r:ℕ} (c:Fin (r+1)) (f:ac (Fin (r+1)) K):be (aA c f)<=be f:=
 ee λm h=>by have d:coeff m (aA c f)≠0:=ar.mp h;rw[eK] at d;have i:coeff (m+bn c 1) f≠0:=λk=>d (by simp[k]);have e:(m+bn c 1:Fin (r+1)→₀ℕ) (o r)<=be f:=ed (f:=λj:Fin (r+1)→₀ℕ=>j (o r)) (ar.mpr i);simp only[dq] at e;omega
lemma lo {r:ℕ} (f:ac (Fin (r+1)) K):be (aA (o r) f)<=be f-1:=
 ee λm e=>by have c:coeff m (aA (o r) f)≠0:=ar.mp e;rw[eK] at c;have h:coeff (m+bn (o r) 1) f≠0:=λj=>c (by simp[j]);have d:(m+bn (o r) 1:Fin (r+1)→₀ℕ) (o r)<=be f:=ed (f:=λi:Fin (r+1)→₀ℕ=>i (o r)) (ar.mpr h);simp only[dq,fy] at d;omega
lemma im {r m:ℕ}
 {f:ac (Fin (r+1)) K} (e:be f< m):aN m f=0:=
 dx λh c=>
 ia (ed (f:=λd:Fin (r+1)→₀ℕ=>d (o r)) c) e
lemma lh {r m:ℕ}
 {f:ac (Fin (r+1)) K} (i:be f=m) (E:0< m):aN m f≠0:=by{
have z:f.support.Nonempty:=by by_contra h;rw[lH] at h;simp[be,h] at i;omega
obtain⟨c,u,x⟩:=l6 f.support z (λy:Fin (r+1)→₀ℕ=>y (o r));have n:c (o r)=m:=x.symm.trans i;intro D;have e:=au (coeff (ax.symm λd:Fin r=>c d.castSucc)) D;rw[bD,eL] at e;have A:ax.symm (bv (λj:Fin r=>(ax.symm λd:Fin r=>c d.castSucc) j) m)=c:=by ext k;refine av (by simp[n]) (λd=>by simp) k
rw[A] at e;exact ar.mp u e}
lemma jR {r:ℕ} (c:u K r≃ₗ[K] u K r) {e:aj K (u K r)} {d:ℕ} {h:W K r} (i:∀I,aq e d (h I)):∀I,aq (e.map (q c)) d (Q (q c) h I):=λI=>by{simp only[Q,aJ];refine bq _ λK' _=>?_;change aq (e.map (q c)) d (aF (q c) (h K')*aV (q c) K' I);rw[bz];exact bh _ _ (b6 (q c) e d (i K'))}
end
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
lemma j6 {r w G:ℕ} [cV (cH 5)] (ak:ae (u l (r+1))) (ed:∀aZ∈ak,aZ≠0) (v:u l (r+1)) (dy:v≠0) (eO:1<=G) (eH:∀(d:aj l (u l (r+1))) (bt:U l d+1=r+1) (br:v ∉ d) (c:u l (r+1)≃ₗ[l] u l (r+1)),d.map (q c)=D l r->c v=Z (o r) 1->(z (F 3 ak) d<=w->¬HasCohom (ab ((F 3 ak).map (q c))) (w-z (F 3 ak) d) (G-1))/\(2<=G->z (F 3 ak) d+1<=w->∀α∈Y (ab ((F 3 ak).map (q c))) (w-z (F 3 ak) d-1) (G-2),M α=0->aS (ab ((F 3 ak).map (q c))) (w-z (F 3 ak) d-1) (G-2) α\/∃cM∈Y (v::F 3 ak) w (G-1),M cM=0/\ai (z (F 3 ak) d) (Q (q c) cM)=α/\(∀i:aj l (u l (r+1)),U l i+1=r+1->i≠d->∀I,aq i (w-(G-1)+1-z (F 3 ak) i) (cM I))))
 {bT:W l (r+1)} (ci:bT∈Y (F 3 ak) w G) (c6:aS (v::F 3 ak) w G bT):
 aS (F 3 ak) w G bT:=by{
classical
let e:=F 3 ak;have du:∀aZ∈e,aZ≠0:=aX 3 ed;simp only[aS,show G≠0 by omega,↓reduceIte] at c6 ⊢;obtain⟨de,ek,dc⟩:=c6;let h:=G-1;have eN:M de∈Y e w (h+1):=by rw[dc,show h+1=G by omega];exact ci
let dd:an (aj l (u l (r+1))):=
 af.filter λd=>U l d+1=r+1/\v ∉ d
let et (bg:an (aj l (u l (r+1)))) (J:W l (r+1)):Prop:=
 ∀d∈bg,∀(bt:U l d+1=r+1) (br:v ∉ d),∃c:u l (r+1)≃ₗ[l] u l (r+1),d.map (q c)=D l r/\c v=Z (o r) 1/\aC (z e d) (Q (q c) J)=0/\ai (z e d) (Q (q c) J)=0
suffices hstep:∀bg ⊆ dd,∃J∈Y (v::e) w h,M J=bT/\et bg J by{
obtain⟨J,bc,a6,bm⟩:=hstep dd (Finset.Subset.refl _)
exact⟨J,iu e du v dy w h bc λd bt br=>
 bm d (ad.mpr ⟨aB _,bt,br⟩) bt br,a6⟩}
intro bg;induction bg using b3 with
| empty=>intro _;exact⟨de,ek,dc,λ_ aH=>(hX _ aH).elim⟩
| insert d bg cU eG=>{
intro c8;obtain⟨J,bc,a6,bm⟩:=eG λa2 bG=>c8 (ew bG);have⟨bt,br⟩:=(ad.mp (c8 (cD d bg))).2;obtain⟨c,bo,bj⟩:=e0 d bt v br;let j:=e.map (q c)
have cF:∀aZ∈j,aZ≠0:=λaZ cG aD=>by obtain⟨a2,bG,rfl⟩:=ba.mp cG;exact du a2 bG (c.injective (by simpa using aD))
have b9:∀aZ∈c v::j,aZ≠0:=λaZ cG=>by{
rcases c1.mp cG with rfl | dQ
{exact λaD=>dy (c.injective (by simpa using aD))}
{exact cF aZ dQ}}
have a4:z j (D l r)=z e d:=by rw[<-bo];exact bw c e d
have a8:z (c v::j) (D l r)=z e d+1:=by rw[aI,bj,al (by simp[az]),a4];omega
let av:=Q (q c) J
have bB:av∈Y (c v::j) w h:=by have:=bW (q c) c.surjective (v::e) w h bc;simpa[j,a9] using this
have cl:M av∈Y j w (h+1):=by rw[show M av=Q (q c) (M J) from cj (q c) J,a6,show h+1=G by omega];exact bW (q c) c.surjective e w G ci
have ec:=ex a8 bB;obtain⟨df,dO⟩:=eH d bt br c bo bj
have d9:∃A∈Y (v::e) w h,M A=bT/\ai (z e d) (Q (q c) A)=0/\(∀i∈bg,U l i+1=r+1->v ∉ i->∃k:u l (r+1)≃ₗ[l] u l (r+1),i.map (q k)=D l r/\k v=Z (o r) 1/\aC (z e i) (Q (q k) A)=0/\ai (z e i) (Q (q k) A)=0):=by{
by_cases eT:w<z e d+1
{
refine⟨J,bc,a6,funext λI=>by{
change C ((-1:l)^I.card)*aN (z e d) (av (insert (o r) (I.map am)))=0
by_cases b7:(insert (o r) (I.map am)).card=h
{
have eY:1<=h:=by rw[<-b7,dJ (by simp[aO])];omega
by_cases cv:w<h
{rw[bB.2.2 cv,aM,aY,ag]}
{rw[dT (aR _ _ (bB.2.1 _)) (by omega),ag]}}
{rw[bB.1 _ b7,aY,ag]}},bm⟩}
have dr:z e d+1<=w:=by omega
have dE:ai (z e d) av∈Y (ab j) (w-z e d-1) (h-1):=by have aH:=iF (c v::j) b9 a8 bB;rwa[show ab (c v::j)=ab j by simp[ab,bj,az]] at aH
have d0:M (ai (z e d) av)=0:=by{
have aH:=gH av ec
have aD:=fw (λn=>by have:=bx j (w-(h+1)) (D l r) (cl.2.1 n);rwa[show r+1-U l ↥(D l r)=1 by rw[bR];omega,a4] at this) (λn _=>aR _ _ (cl.2.1 n)) cl.1
rw[aD] at aH;exact eU.mp aH.symm}
by_cases co:h=0
{exact⟨J,bc,a6,funext λI=>by change C _*aN _ (av _)=0;rw[bB.1 _ (by simp[co]),aY,ag],bm⟩}
rcases dO (by omega) dr (ai (z e d) av) (by rw[show G-2=h-1 by omega];exact dE) d0 with c2 |⟨dp,dB,ee,dW,dZ⟩
{
by_cases eS:h=1
{
have cZ:ai (z e d) av=0:=by simpa[aS,show G-2=0 by omega] using c2
exact⟨J,bc,a6,cZ,bm⟩}
{
have dD:aS (ab j) (w-z e d-1) (h-1) (-ai (z e d) av):=by{simp only[aS,show G-2≠0 by omega,show h-1≠0 by omega,↓reduceIte] at c2 ⊢;obtain⟨er,el,ev⟩:=c2;exact⟨-er,bP _ el,by rw[cc,ev]⟩}
simp only[aS,show h-1≠0 by omega,↓reduceIte] at dD;obtain⟨cQ,d7,d1⟩:=dD;obtain⟨eh,db,cu,ch,eM,_⟩:=fB j cF (w-z e d-1) (h-2) cQ d7;rw[a4] at db cu ch;obtain⟨aE,cw,ef⟩:=fW j;let T:W l (r+1):=O (aK j (D l r)) (P cQ);let ax:W l (r+1):=aE⁻¹•N (o r) T
have ey:ca (h-1) ax:=λI bF=>by{
change aE⁻¹•(if o r∈I then C (ah l (o r) (I.erase (o r)))*T (I.erase (o r)) else 0)=0
by_cases E:o r∈I
{
rw[aw E]
have dR:(I.erase (o r)).card≠h-2:=λeQ=>bF (by have aT:=cS E;have cf:1<=I.card:=eb.mpr ⟨_,E⟩;omega);rw[show T (I.erase (o r))=0 from eh _ dR,ag,cb]}
{rw[al E,cb]}}
have dj:∀i S bC I,aq i (w-(h-1)+1-z j i) (ax I):=λi S bC I=>by rw[show ax I=aE⁻¹•N (o r) T I from rfl,bs];exact bh i _ (it i (o r) (λn=>bd i (by omega) (eM i S bC n)) I)
have dU:ax∈Y (c v::j) w (h-1):=by{
rw[bL (c v::j) b9]
refine⟨ey,λdS=>funext λI=>by{
change aE⁻¹•(if o r∈I then C (ah l (o r) (I.erase (o r)))*T (I.erase (o r)) else 0)=0
by_cases E:o r∈I
{
have ea:w-z e d-1+z e d<h-2:=by change z e d+1<=w at dr;omega
rw[aw E,show T=0 from db ea,aM,ag,cb]}
{rw[al E,cb]}},
 λI bF=>⟨by{
change aE⁻¹•(if o r∈I then C (ah l (o r) (I.erase (o r)))*T (I.erase (o r)) else 0) |> λp=>p.IsHomogeneous (w-(h-1))
by_cases E:o r∈I
{
rw[aw E,dt]
have ej:w-(h-1)=w-z e d-1+z e d-(h-2):=by omega
rw[ej];have eE:=cu (I.erase (o r)) (by have:=cS E;omega);have cw:=(b5 (Fin (r+1)) aE⁻¹).mul ((b5 (Fin (r+1)) (ah l (o r) (I.erase (o r)))).mul eE);simpa only[aQ] using cw}
{rw[al E,cb];exact a1 _ _ _}},
 λi S=>by{
by_cases aP:i=D l r
{
rw[aP,cy];apply (cn _ _ _).mpr;intro x V
change x∈(aE⁻¹•(if o r∈I then C (ah l (o r) (I.erase (o r)))*T (I.erase (o r)) else 0)).support at V;rw[dt] at V
by_cases E:o r∈I
{
rw[aw E,<-bk] at V
have ds:x∈(T (I.erase (o r))).support:=by rw[ar,<-aL,c7] at V;exact ar.mpr λaD=>V (by rw[aD,ag])
have eP:x (o r)<=z e d:=ch _ x ds;have c5:(e9 1) x=w-z e d-1+z e d-(h-2):=cu _ (by have:=cS E;omega) (ar.mp ds);rw[bf,bp _ _ (λ_=>by simp),bO] at c5;have c3:∑y∈af.filter (λy:Fin (r+1)=>y.val<r),x y=∑y:Fin r,x y.castSucc:=cE (λy ei=>⟨y.val,(ad.mp ei).2⟩) (λ_ _=>aB _) (λ_ _ _ _ bN=>Fin.ext (by simpa using au Fin.val bN)) (λbS _=>⟨bS.castSucc,by simp[bS.2],by ext;rfl⟩) (λ_ _=>rfl)
have eW:(∑y:Fin r,x y.castSucc)+x (o r)=w-z e d-1+z e d-(h-2):=by simpa[ez] using c5
rw[<-cy,a8,c3];omega}
{rw[al E,ag] at V;simp at V}}
{exact bd i (by rw[aI];omega) (dj i S aP I)}}⟩⟩}
let H:=Q (q c.symm) ax
have bl:H∈Y (v::e) w (h-1):=by have:=bW (q c.symm) c.symm.surjective (c v::j) w (h-1) dU;convert this using 2;simp[j,b1,cK,gW]
have dF:M ax=-(aE⁻¹•N (o r) (M T)):=by simp only[ax];rw[bU,f8,fg]
have eC:ai (z e d) (M ax)=ai (z e d) av:=by{
rw[dF]
have eV:∀n x,x∈(M T n).support->x (o r)<=z e d:=λn x V=>by{
simp only[M,N] at V;obtain⟨y,_,E⟩:=fm.mp (fN V);split_ifs at E
{
have dA:x∈(aA y (T (n.erase y))).support:=by{rw[ar,c7] at E;exact ar.mpr λaD=>E (by rw[aD,ag])}
rw[ar,eK] at dA;have:(x+bn y 1:Fin (r+1)→₀ℕ) (o r)<=z e d:=ch _ _ (ar.mpr λaD=>dA (by rw[aD,cq]));simp only[dq] at this
by_cases dl:y=o r
{subst dl;simp at this;omega}
{simp[cs (Ne.symm dl)] at this;exact this}}
{simp at E}}
have eF:ai (z e d) (-(aE⁻¹•N (o r) (M T)))=-(aE⁻¹•ai (z e d) (N (o r) (M T))):=by funext I;simp only[ai,cz,bi,dt,kr,cO];ring
rw[eF]
have dG:ai (z e d) (N (o r) (M T))=aC (z e d) (M T):=funext λI=>by{
simp only[ai,aC,N,cD,↓reduceIte,dX (by simp[aO]:o r ∉ I.map am),cO]
have eu:ah l (o r) (I.map am)=(-1:l)^I.card:=by unfold ah;rw[iz (λa2 bG=>by obtain⟨d6,_,rfl⟩:=bX.mp bG;exact gB d6),dh]
rw[eu,<-bk,<-aL,<-cr,<-cJ,cI,neg_one_sq,hw,bV,bK]}
rw[dG,f5 T (λn x V=>by have:=ch n x V;omega)]
have dI:aC (z e d) T=aE•cQ:=funext λI=>by simp only[aC,T,O,fb,bi];rw[<-a4,show z j (D l r)=z j (D l r)+0 from (aW _).symm,en (eo j (D l r)) (λm V=>dP (cC _ m V)),ef,eZ,aw rfl,<-dt]
rw[dI,bU,bu,b4 cw,bI,d1,eX]}
refine⟨J-M H,bQ _ bc (by have:=c0 bl;rwa[show h-1+1=h by omega] at this),by rw[cA,d4,cB,a6],
 by rw[show Q (q c) (J-M H)=av-M ax by rw[cT,<-cj];dsimp[av,H];rw[show Q (q c) (Q (q c.symm) ax)=ax from cY c.symm ax],
 d3,eC,bJ],
 λi aG S a5=>?_⟩
obtain⟨k,be,bM,b2,bE⟩:=bm i aG S a5
have cX:i.map (q c)≠D l r:=λaP=>cU (by{
rw[<-bo] at aP;have:i=d:=by ext a2;have:=SetLike.ext_iff.mp aP (c a2);simp[b0] at this;exact this
exact this ▸ aG})
have bY:∀I,aq (D l r) (w-h+1-z e i) (Q (q k) (M H) I):=λI=>by{
by_cases eA:w<h
{
have cx:M H=0:=(c0 bl).2.2 (by omega)
rw[cx,cL,aM];exact ap _}
rw[show M H=Q (q c.symm) (M ax) from by rw[cj]];simp only[Q];rw[aJ];refine bq _ λL _=>?_
have aT:=b6 (q k) i (w-h+1-z e i) (by{change aq i (w-h+1-z e i) ((∑a0:an (Fin (r+1)),O (aF (q c.symm) (M ax a0)) (aV (q c.symm) a0)) L);rw[aJ];refine bq _ λa0 _=>?_;have cf:=hM (i.map (q c)) (λn=>dj _ (by rw[cW];exact S) cX n) a0;have bH:=b6 (q c.symm) (i.map (q c)) _ cf;rw[show (i.map (q c)).map (q c.symm)=i by ext a2;simp[b0],bw] at bH;dsimp[O];rw[bz];exact bh i _ (bd i (by omega) bH)})
rw[be] at aT;change aq _ _ (aF _ _*_);rw[bz];exact bh _ _ aT}
have a3:=bW (q k) k.surjective (v::e) w h (by have:=c0 bl;rwa[show h-1+1=h by omega] at this)
exact⟨k,be,bM,by rw[show Q (q k) (J-M H)=Q (q k) J-Q (q k) (M H) by simp[cT],
 eI,b2,fV bY (λn _=>aR _ _ (a3.2.1 n)) a3.1,bJ],
 by rw[show Q (q k) (J-M H)=Q (q k) J-Q (q k) (M H) by simp[cT],
 d3,bE,fw bY (λn _=>aR _ _ (a3.2.1 n)) a3.1,bJ]⟩}}
{
refine⟨J-dp,bQ _ bc dB,by rw[cA,a6,ee,cB],
 by rw[cT,d3,dW,bJ],λi aG S a5=>?_⟩
obtain⟨k,be,bM,b2,bE⟩:=bm i aG S a5;have dK:i≠d:=λbN=>cU (bN ▸ aG)
have dg:∀I,aq (D l r) (w-h+1-z e i) (Q (q k) dp I):=λI=>by simp only[Q,aJ,O];refine bq _ λL _=>?_;have aT:=b6 (q k) i _ (dZ i S dK L);rw[be] at aT;change aq _ _ (aF _ _*_);rw[bz];exact bh _ _ aT
have cd:=bW (q k) k.surjective (v::e) w h dB;have dY:=fV dg (λn _=>aR _ _ (cd.2.1 n)) cd.1;have cZ:=fw dg (λn _=>aR _ _ (cd.2.1 n)) cd.1
exact⟨k,be,bM,by rw[cT,eI,b2,dY,bJ],
 by rw[cT,d3,bE,cZ,bJ]⟩}}
obtain⟨A,ce,b8,c4,cP⟩:=d9
have bZ:Q (q c) A∈Y (c v::j) w h:=by have:=bW (q c) c.surjective (v::e) w h ce;simpa[j,a9] using this
have d8:=ex a8 bZ
by_cases eR:w<z e d
{
refine⟨A,ce,b8,λi aG S a5=>?_⟩
rcases dC.mp aG with rfl | bv
{
exact⟨c,bo,bj,funext λI=>by{
simp only[aC,aM]
by_cases b7:(I.map am).card=h
{
by_cases cv:w<h;rw[bZ.2.2 cv,aM,aY]
exact dT (aR _ _ (bZ.2.1 _)) (by omega)}
{rw[bZ.1 _ b7,aY]}},c4⟩}
{exact cP i bv S a5}}
have dn:z e d<=w:=by omega
have di:aC (z e d) (Q (q c) A)∈Y (ab j) (w-z e d) h:=by have aH:=jU (c v::j) b9 a8 bZ;rwa[show ab (c v::j)=ab j by simp[ab,bj,az]] at aH
have da:M (aC (z e d) (Q (q c) A))=0:=by{
have cN:M (Q (q c) A)∈Y j w (h+1):=by rw[show M (Q (q c) A)=Q (q c) (M A) from cj (q c) A,b8,show h+1=G by omega];exact bW (q c) c.surjective e w G ci
have aH:=f5 (Q (q c) A) d8
have aD:=fV (λn=>by have:=bx j (w-(h+1)) (D l r) (cN.2.1 n);rwa[show r+1-U l ↥(D l r)=1 by rw[bR];omega,a4] at this) (λn _=>aR _ _ (cN.2.1 n)) cN.1
rw[aD] at aH;exact aH.symm}
by_cases co:h=0
{
have d2:aC (z e d) (Q (q c) A)=0:=by{by_contra bC;exact df dn ⟨_,by rw[show G-1=h by omega];exact di,da,by simp[aS,show G-1=0 by omega];exact bC⟩}
refine⟨A,ce,b8,λi aG S a5=>?_⟩;rcases dC.mp aG with rfl | bv;exact⟨c,bo,bj,d2,c4⟩;exact cP i bv S a5}
{
have dx:aS (ab j) (w-z e d) h (aC (z e d) (Q (q c) A)):=by{by_contra bC;exact df dn ⟨_,di,da,bC⟩}
simp only[aS,co,↓reduceIte] at dx;obtain⟨bD,dv,dL⟩:=dx;obtain⟨es,dm,ck,dk,dz,_⟩:=fB j cF (w-z e d) (h-1) bD dv;rw[a4] at dm ck dk;obtain⟨cg,dN,dM⟩:=fW j;let ao:W l (r+1):=cg⁻¹•O (aK j (D l r)) (P bD)
have ct:ao∈Y (c v::j) w (h-1):=by{
by_cases dV:w-z e d<h-1
{
have eL:bD=0:=dv.2.2 dV
have dH:ao=0:=by funext I;simp[ao,eL,O,P]
rw[dH];exact ap _}
refine ay _ cg⁻¹ ?_;rw[bL (c v::j) b9];have eD:w-(h-1)=w-z e d+z e d-(h-1):=by omega
refine⟨es,λdS=>dm (by omega),λI bF=>⟨by rw[eD];exact ck I bF,λi S=>?_⟩⟩
by_cases aP:i=D l r
{
rw[aP];have ep:aq (cp l ((λcm:Fin (r+1)=>Z cm (1:l)) ''(af.filter (λcm:Fin (r+1)=>cm.val<r):Set (Fin (r+1))))) (w-(h-1)+1-z (c v::j) (D l r)) (O (aK j (D l r)) (P bD) I):=by{
apply (cn _ _ _).mpr;intro x V;have aT:x (o r)<=z e d:=dk I x V;have dw:(e9 1) x=w-z e d+z e d-(h-1):=ck I bF (ar.mp V);rw[bf,bp _ _ (λ_=>by simp),bO] at dw;have c3:∑y∈af.filter (λy:Fin (r+1)=>y.val<r),x y=∑y:Fin r,x y.castSucc:=cE (λy E=>⟨y.val,(ad.mp E).2⟩) (λ_ _=>aB _) (λ_ _ _ _ bN=>Fin.ext (by simpa using au Fin.val bN)) (λbS _=>⟨bS.castSucc,by simp[bS.2],by ext;rfl⟩) (λ_ _=>rfl)
have c5:(∑y:Fin r,x y.castSucc)+x (o r)=w-z e d+z e d-(h-1):=by simpa[ez] using dw
rw[c3,a8];omega}
rwa[<-cy] at ep}
{exact bd i (by rw[aI];omega) (dz i S aP I)}}
let H:=Q (q c.symm) ao
have bl:H∈Y (v::e) w (h-1):=by have:=bW (q c.symm) c.symm.surjective (c v::j) w (h-1) ct;convert this using 2;simp[j,b1,cK,gW]
let aU:=A-M H;have eJ:aU∈Y (v::e) w h:=bQ _ ce (by have:=c0 bl;rwa[show h-1+1=h by omega] at this)
have eg:aC (z e d) ao=bD:=funext λI=>by simp only[ao,aC,bi,dt,cO,O,fb];rw[show z e d=z e d+0 from (aW _).symm,en (by rw[<-a4];exact eo j (D l r)) (λm V=>dP (cC _ m V)),show aN (z e d) (aK j (D l r))=C cg by rw[<-a4,dM],eZ,aw rfl,<-bk,<-aL,b4 dN,bV,bK]
have eB:ai (z e d) ao=0:=funext λI=>by simp[ao,ai,bs,cO,O,P,aY]
have c9:Q (q c) aU=Q (q c) A-M ao:=by rw[show Q (q c) aU=Q (q c) A-M (Q (q c) H) by simp[aU,cT,<-cj],show Q (q c) H=ao from cY c.symm ao]
refine⟨aU,eJ,by rw[show M aU=M A-M (M H) from cA _ _,d4,cB,b8],λi aG S a5=>?_⟩;rcases dC.mp aG with rfl | bv
{
exact⟨c,bo,bj,by rw[c9,eI,f5 ao (ex a8 ct),eg,dL,bJ],
by rw[c9,d3,c4,gH ao (ex a8 ct),eB,a7,bA,bJ]⟩}
{
obtain⟨k,be,bM,b2,bE⟩:=cP i bv S a5
have cX:i.map (q c)≠D l r:=λaP=>cU (by{
rw[<-bo] at aP;have:i=d:=by ext a2;have:=SetLike.ext_iff.mp aP (c a2);simp[b0] at this;exact this
exact this ▸ bv})
have bY:∀I,aq (D l r) (w-h+1-z e i) (Q (q k) (M H) I):=λI=>by{
by_cases eA:w<h
{
have cx:M H=0:=(c0 bl).2.2 (by omega)
rw[cx,cL,aM];exact ap _}
rw[show M H=Q (q c.symm) (M ao) from by rw[cj]];simp only[Q];rw[aJ];refine bq _ λL _=>?_
have aT:=b6 (q k) i (w-h+1-z e i) (by{
change aq i (w-h+1-z e i) ((∑a0:an (Fin (r+1)),O (aF (q c.symm) (M ao a0)) (aV (q c.symm) a0)) L);rw[aJ];refine bq _ λa0 _=>?_
have cf:=hM (i.map (q c)) (λn=>by change aq (i.map (q c)) (w-(h-1)+1-z j (i.map (q c))) (cg⁻¹•O (aK j (D l r)) (P bD) n);rw[dt];exact bh _ _ (bd _ (by rw[a4];omega) (dz _ (by rw[cW];exact S) cX n))) a0
have bH:=b6 (q c.symm) (i.map (q c)) _ cf;rw[show (i.map (q c)).map (q c.symm)=i by ext a2;simp[b0],bw] at bH;dsimp[O];rw[bz];exact bh i _ (bd i (by omega) bH)})
rw[be] at aT;change aq _ _ (aF _ _*_);rw[bz];exact bh _ _ aT}
have a3:=bW (q k) k.surjective (v::e) w h (by have:=c0 bl;rwa[show h-1+1=h by omega] at this)
exact⟨k,be,bM,by rw[show Q (q k) aU=Q (q k) A-Q (q k) (M H) by simp[aU,cT],
 eI,b2,fV bY (λn _=>aR _ _ (a3.2.1 n)) a3.1,bJ],
 by rw[show Q (q k) aU=Q (q k) A-Q (q k) (M H) by simp[aU,cT],
 d3,bE,fw bY (λn _=>aR _ _ (a3.2.1 n)) a3.1,bJ]⟩}}}}
set_option maxHeartbeats 4800000 in
lemma mm [cV (cH 5)]:∀(r:ℕ) (e:ae (u l r)),(∀d∈e,d≠0)->∀w x,HasCohom (F 3 e) w x->2*5*x<=2*w+5*ak e:=by{
intro r;induction r using j8 with
| h r ga=>{
cases r with
| zero=>{
intro e _ w x ⟨cd,cM,_,bX⟩
have gG:x=0:=by by_contra cA;have mE:cd=0:=funext λI=>cM.1 I (by rw[Subsingleton.elim I ∅,kz];exact Ne.symm cA);subst mE;exact bX (by simp[aS,cA];exact⟨0,ap _,a7⟩)
subst gG;simp}
| succ c=>{
have du:∀(eN:ae (u l c)),(∀d∈eN,d≠0)->∀ek ew,HasCohom (F 3 eN) ek ew->2*5*ew<=2*ek+5*ak eN:=ga c (by omega);intro e c7 w x ey;by_contra fV;push Not at fV
have gw:5 ∣ w:=by{
by_contra lm;have jM:(w:l)≠0:=λH=>lm ((gs w 5).mp H)
have fw:1<=x:=by{
by_contra cA;have gG:x=0:=by omega
subst gG;simp at fV}
obtain⟨α,hU,dZ,bX⟩:=ey;obtain⟨hv,kn,j5,kq,fF,_⟩:=iT (F 3 e) (aX 3 c7) w x fw jM hU dZ
have lH:∃t∈hv,True:=by{
by_contra jv;push Not at jv;have gD:hv=[]:=by cases hv with | nil=>rfl | cons a j=>exact(jv a (by simp)).elim
rw[gD,ic,k2,aW] at fF;exact bX (by simp[aS,show x≠0 by omega];exact⟨j5,kq,fF.symm⟩)}
obtain⟨⟨k,n,cm⟩,ht_mem,_⟩:=lH;obtain⟨cJ,cX,fi,hd,hg,jl⟩:=kn (k,n,cm) ht_mem
have nA:1<=z e k:=by by_contra cA;push Not at cA;exact gk _ (aX 3 c7) k cJ (by rw[bc];omega) ⟨α,hU,dZ,bX⟩
have kh:ab ((F 3 e).map (q n))=F 3 (ab (e.map (q n))):=by rw[bT,dY]
have ck:∀d∈ab (e.map (q n)),d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have iv:HasCohom (F 3 (ab (e.map (q n)))) (w-3*z e k) (x-1):=by rw[<-kh];have eO:=bc 3 e k;rw[eO] at hd jl;exact⟨cm,hd,hg,jl⟩
have gq:=du _ ck _ _ iv;have i6:=d1 (e.map (q n));rw[c8 n e,<-cX,bw] at i6;rw[bc] at fi;dsimp only at i6 fi iv gq;omega}
have hO:∀k:aj l (u l (c+1)),U l k+1=c+1->2<=z e k:=by{
intro k cJ;by_contra fj;push Not at fj
by_cases cA:z e k=0
{exact gk _ (aX 3 c7) k cJ (by rw[bc,cA,ag]) ey}
{exact gE (by decide) e c7 du k cJ (by omega) (by obtain⟨ik,rfl⟩:=gw;omega) ey}}
have gh:∀k:aj l (u l (c+1)),U l k+1=c+1->3<=z e k:=by{
intro k cJ;by_contra fj;push Not at fj;have bE:z e k=2:=by have:=hO k cJ;omega
have fY:∃v∈e,v ∉ k:=by{
by_contra dK;push Not at dK
have:z e k=0:=by{
clear bE hO ey fV fj;induction e with
| nil=>simp[bS]
| cons a y kr=>{
rw[aI,aw (dK a (by simp)),aQ];exact kr (λd L=>c7 d (by simp[L])) (λd L=>dK d (by simp[L]))}}
omega}
obtain⟨v,ly,c9⟩:=fY;obtain⟨fm,dT⟩:∃fm,e.Perm (v::fm):=⟨e.erase v,kl ly⟩;have dn:=jF (by decide) e c7 du hO gw fV v fm dT ey
have kV:z fm k=1:=by have:=(dT.filter (λd=>decide (d ∉ k))).length_eq;simp only[z] at bE ⊢;rw[br,aw (by simp[c9]),ct] at this;omega
have n3:ak fm<=ak e+1:=by rw[ib dT];exact kd v fm
have l8:2*w+5*ak e+5<=2*5*x:=by obtain⟨ik,rfl⟩:=gw;omega
exact gE (by decide) fm (λd L=>c7 d (dT.symm.subset (by simp[L]))) du k cJ kV (by obtain⟨ik,rfl⟩:=gw;omega) dn}
have fw:1<=x:=by{
by_contra cA;have gG:x=0:=by omega
subst gG;simp at fV}
have hV:∀v:u l (c+1),v≠0->¬HasCohom (aD (w+1) v++F 3 e) w x:=by{
intro v gf k8
have kC:∃k:aj l (u l (c+1)),U l k+1=c+1/\v ∉ k:=by{
have⟨f,g1⟩:∃f:u l (c+1)→ₗ[l] l,f v=1:=by obtain⟨i9,ke⟩:=Function.ne_iff.mp gf;refine⟨(v i9)⁻¹•gL i9,by simp[b4 ke]⟩
refine⟨cg f,?_,λe2=>by have:=fo.mp e2;rw[g1] at this;exact one_ne_zero this⟩;have aU:=eu f
have mr:U l (e7 f)=1:=by have kf:e7 f=⊤:=eV.mpr λa _=>⟨a•v,by simp[c5,g1]⟩;rw[kf,bF,iS]
rw[mr,a5] at aU;omega}
obtain⟨na,ml,k5⟩:=kC;obtain⟨gY,_,jU⟩:=e0 na ml v k5;let aH:=e.map (q gY);let eP:=(aH.map (S c)).filter (λd=>decide (d≠0));have hW:∀d∈eP,d≠0:=λd L=>cf (co.mp L).2
have nZ:ak eP<=ak e:=by rw[<-c8 gY e];convert jk aH
have nl:HasCohom (aD (w+1) (Z (o c) (1:l))++F 3 aH) w x:=by have cA:=(jZ gY _ w x).mp k8;rw[eH,fn,bT] at cA;simpa[hE,jU,aH] using cA
have fC:∀d∈aH,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;exact c7 J cI (gY.injective (by simpa using H))
have jd:∀i,Y (aD (w+1) (Z (o c) 1)++F 3 aH) w i=Y (aD (w+1) (Z (o c) (1:l))++(F 3 eP).map (A c)) w i:=λi=>by{
have dI:(Z (o c) (1:l):u l (c+1))≠0:=λH=>by have a6:=ao H (o c);simp at a6
have jX:∀d∈aD (w+1) (Z (o c) (1:l))++F 3 aH,d≠0:=λd L=>by rcases di.mp L with a6 | bE;rw[dg a6];exact dI;exact aX 3 fC d bE
have k7:∀d∈aD (w+1) (Z (o c) (1:l))++(F 3 eP).map (A c),d≠0:=λd L=>by{
rcases di.mp L with a6 | bE;rw[dg a6];exact dI
obtain⟨J,cI,rfl⟩:=ba.mp bE;exact λH=>aX 3 hW J cI (by ext j;simpa[A] using ao H j.castSucc)}
ext cd;rw[bL _ jX,bL _ k7];refine and_congr_right λ_=>and_congr_right λ_=>forall_congr' λI=>forall_congr' λ_=>and_congr_right λ_=>forall_congr' λk=>forall_congr' λ_=>?_
by_cases c9:Z (o c) (1:l)∈k
{
have eO:z (aD (w+1) (Z (o c) 1)++F 3 aH) k=z (aD (w+1) (Z (o c) 1)++(F 3 eP).map (A c)) k:=by{
simp only[bB,cN,c9,↓reduceIte,aQ];rw[bc,bT,bc];congr 1
have gz:∀j:ae (u l (c+1)),z j k=z (((j.map (S c)).filter (λd=>decide (d≠0))).map (A c)) k:=λj=>by{
induction j with
| nil=>simp[bS]
| cons a t fO=>{
have ez:a-a (o c)•Z (o c) (1:l)=A c (S c a):=by ext m;refine av (by simp[A]) (λcv=>by simp[A,S,aO]) m
have hx:a∈k ↔ A c (S c a)∈k:=by rw[<-ez];exact⟨λfE=>bQ _ fE (ay _ _ c9),λhH=>by have aU:=aE _ hH (ay _ (a (o c)) c9);simpa[sub_add_cancel] using aU⟩
rw[a9,br,aI]
by_cases fG:S c a=0
{
have g1:decide (S c a≠0)=false:=decide_eq_false (not_not.mpr fG)
simp only[fG,ne_eq,f4,c3,cx,↓reduceIte,hx.mpr (by rw[fG,bH];exact ap k),aQ,fO]}
{
have j4:decide (S c a≠0)=true:=decide_eq_true fG
simp only[j4,↓reduceIte,a9,aI,fO]
by_cases hc:a∈k
{rw[aw hc,aw (hx.mp hc)]}
{rw[al hc,al (λaU=>hc (hx.mpr aU))]}}}}
convert gz aH}
rw[eO]}
{
have a6:w+1<=z (aD (w+1) (Z (o c) 1)++F 3 aH) k:=by{rw[bB,cN,al c9];omega}
have bE:w+1<=z (aD (w+1) (Z (o c) 1)++(F 3 eP).map (A c)) k:=by rw[bB,cN,al c9];omega
rw[show w-i+1-_=0 by omega,show w-i+1-_=0 by omega]}}
obtain⟨cd,cM,dZ,bX⟩:=nl
exact kS (dR (w+1)) eP hW (ak eP) (du eP hW) (by omega)
 ⟨cd,jd x ▸ cM,dZ,λd8=>bX (by simpa[aS,show x≠0 by omega,jd (x-1)] using d8)⟩}
have l8:2*w+5*ak e+5<=2*5*x:=by obtain⟨ik,rfl⟩:=gw;omega
let fg (k:aj l (u l (c+1))):Prop:=
 U l k+1=c+1/\
 z e k=3/\
 10<=w/\
 ∃n:u l (c+1)≃ₗ[l] u l (c+1),k.map (q n)=D l c/\ak (ab (e.map (q n)))=ak e+1/\HasCohom (F 3 (ab (e.map (q n)))) (w-10) (x-2)
have il:∀v:u l (c+1),v≠0->∃k,fg k/\v ∉ k:=by{
intro v gf;by_contra iE;push Not at iE
have mC:∀t:ℕ,HasCohom (aD t v++F 3 e) w x->HasCohom (aD (t+1) v++F 3 e) w x:=by{
intro t ⟨cd,cM,dZ,bX⟩;let cr:=aD t v++F 3 e
have lS:∀d∈cr,d≠0:=λd L=>by rcases di.mp L with a6 | bE;rw[dg a6];exact gf;exact aX 3 c7 d bE
have l2:∀(k:aj l (u l (c+1))) (cJ:U l k+1=c+1) (c9:v ∉ k) (n:u l (c+1)≃ₗ[l] u l (c+1)),k.map (q n)=D l c->n v=Z (o c) 1->(z cr k<=w->¬HasCohom (ab (cr.map (q n))) (w-z cr k) (x-1))/\(2<=x->z cr k+1<=w->¬HasCohom (ab (cr.map (q n))) (w-z cr k-1) (x-2)):=by{
intro k cJ c9 n cX eh
have jc:z cr k=3*z e k+t:=by rw[show cr=aD t v++F 3 e from rfl,bB,cN,al c9,bc];omega
let bK:=ab (e.map (q n))
have dJ:ab (cr.map (q n))=F 3 bK:=by{
have cA:ab ((aD t v).map (q n))=[]:=by rw[fn,hE,eh,fz,al (by simp[az])]
rw[show cr=aD t v++F 3 e from rfl,eH,fD,cA,fq,bT,dY]}
have ck:∀d∈bK,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have hb:ak bK+2<=ak e+z e k:=by have a6:=d1 (e.map (q n));rwa[c8 n e,<-cX,bw] at a6
have ha:=gh k cJ;rw[dJ]
refine⟨λfi dn=>by have:=du bK ck _ _ dn;omega,
 λg2 g4 dn=>by{
have gq:=du bK ck _ _ dn;have dN:z e k=3:=by omega
have fe:ak bK=ak e+1:=by omega
have g6:t=0:=by omega
exact c9 (iE k ⟨cJ,dN,by omega,n,cX,fe,by rw[show w-10=w-z cr k-1 by omega];exact dn⟩)}⟩}
exact⟨cd,eT v cr w x cM,dZ,λd8=>bX (h9 cr lS v gf w x fw l2 cM d8)⟩}
have fP:∀i:ℕ,HasCohom (aD i v++F 3 e) w x:=λi=>by induction i with | zero=>simpa using ey | succ i gp=>exact mC i gp
exact hV v gf (fP (w+1))}
have g9:∀k,fg k->2*w+5*ak e+5=2*5*x:=by{
intro k ⟨cJ,dN,jG,n,cX,fe,ls⟩
have ck:∀d∈ab (e.map (q n)),d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have gq:=du _ ck _ _ ls;omega}
have hJ:c4 e:=by{
let fk (aT:aj l (u l (c+1))):ℤ:=(aG e aT:ℤ)-2*(U l aT:ℤ)
have iC:∀k,fg k->∃cr:aj l (u l (c+1)),cr<=k/\(∀aT,fk aT<=fk cr):=by{
intro k ⟨cJ,dN,_,n,cX,fe,_⟩
have la:ak (ab (e.map (q n)))+2=ak e+z e k:=by rw[fe,dN]
obtain⟨cr,hj,nL⟩:=lj cJ n cX la;refine⟨cr,hj,λaT=>?_⟩;have nV:2*(c+1-U l aT)<=ak e+z e aT:=(c2 e _).mp (dR _) aT;have jg:=dW e aT;have nP:=dW e cr
have n7:U l aT<=c+1:=by simpa[a5] using dz aT
have nY:U l cr<=c+1:=by simpa[a5] using dz cr
simp only[fk];omega}
classical
let e5:=af.filter λcr:aj l (u l (c+1))=>∀aT,fk aT<=fk cr
have mK:(⊥:aj l (u l (c+1)))∈e5:=by{
have lN:∃k,fg k:=by obtain⟨k,cJ,_⟩:=il (Z (o c) 1) (λH=>by have:=ao H (o c);simp[nx] at this);exact⟨k,cJ⟩
obtain⟨mO,kb⟩:=lN;obtain⟨l7,_,ln⟩:=iC mO kb;have jx:e5.Nonempty:=⟨l7,ad.mpr ⟨aB _,ln⟩⟩
have jC:∀ce:an (aj l (u l (c+1))),ce.Nonempty->(∀cr∈ce,cr∈e5)->ce.inf id∈e5:=by{
intro ce;induction ce using b3 with
| empty=>intro aU;simp at aU
| insert f5 ce nS cs=>{
intro _ dK;by_cases jr:ce=∅
{subst jr;simpa using dK f5 (by simp)}
{
have lE:ce.Nonempty:=hF.mpr jr
have lT:=(ad.mp (dK f5 (by simp))).2;have kF:=(ad.mp (cs lE (λcr nf=>dK cr (by simp[nf])))).2;rw[Finset.inf_insert];refine ad.mpr ⟨aB _,λaT=>?_⟩;have iA:=iN e f5 (ce.inf id);have g3:=df f5 (ce.inf id);have a6:=lT (f5 ⊔ ce.inf id);have bE:=kF aT;simp only[fk,id] at a6 bE ⊢;omega}}}
have n8:=(ad.mp (jC e5 jx (λ_ aU=>aU))).2
have md:e5.inf id=⊥:=by{
by_contra hY
have fY:∃v∈e5.inf id,v≠0:=by by_contra dK;push Not at dK;exact hY (ft.mpr λJ cI=>dK J cI)
obtain⟨v,l1,dI⟩:=fY;obtain⟨k,ep,c9⟩:=il v dI;obtain⟨cr,hj,mb⟩:=iC k ep;exact c9 (hj ((Finset.inf_le (f:=id) (ad.mpr ⟨aB cr,mb⟩)) l1))}
rw[<-md];exact jC e5 jx (λ_ aU=>aU)}
intro aT;have:=(ad.mp mK).2 aT
have nc:aG e (⊥:aj l (u l (c+1)))=0:=by simp only[aG];rw[iI.mpr (λd L=>by simp[c7 d L])];rfl
simp only[fk,nc,eA] at this;omega}
have iq:∀k,fg k->∀(n:u l (c+1)≃ₗ[l] u l (c+1)),k.map (q n)=D l c->∀(v:u l (c+1)),v ∉ k->n v=Z (o c) 1->(aZ e=⊥\/∃dv:aj l (u l (c+1)),a0 e dv/\dv≠⊥/\v∈dv/\¬dv<=k/\∀cP,a0 e cP->cP≠⊥->cP<=dv->cP=dv)->10<=w->∀α∈Y (ab ((F 3 e).map (q n))) (w-10) (x-2),M α=0->¬aS (ab ((F 3 e).map (q n))) (w-10) (x-2) α->∃db∈Y (v::F 3 e) w (x-1),M db=0/\ai 9 (Q (q n) db)=α/\(∀E:aj l (u l (c+1)),U l E+1=c+1->E≠k->∀I,aq E (w-(x-1)+1-z (F 3 e) E) (db I)):=by{
intro k ep n cX v c9 eh jV fL α hU dF nF;have⟨cJ,dN,_,_,_,hdefH,_⟩:=ep;let aH:=e.map (q n);let y:=ab aH
have fC:∀d∈aH,d≠0:=λd L H=>by obtain⟨eY,eI,rfl⟩:=ba.mp L;exact c7 eY eI (n.injective (by simpa using H))
have ck:∀d∈y,d≠0:=λd L H=>by obtain⟨eY,eI,rfl⟩:=ba.mp L;obtain⟨jP,mi⟩:=co.mp eI;exact fC eY jP (by ext m;refine av (by simpa[az] using cf mi) (λj=>by simpa[S] using ao H j) m)
have fK:c4 aH:=λaT=>by{
have:=hJ (aT.map (q n.symm))
have f7:aG e (aT.map (q n.symm))=aG aH aT:=by have cA:=er n.symm aH aT;rw[show aH.map (q n.symm)=e by simp[aH,b1,cK,gW,jo]] at cA;exact cA
rw[f7,cW] at this;exact this}
have eK:c4 y:=hN fK;have hL:z aH (D l c)=3:=by rw[<-cX,bw,dN]
have iR:ab ((F 3 e).map (q n))=F 3 y:=by rw[bT,dY]
have fM:α∈Y (F 3 y) (w-10) (x-2):=by rwa[<-iR]
have l0:ak y=ak e+1:=by{
have a6:=hdefH;have bE:=d1 aH;rw[c8 n e,<-cX,bw,dN] at bE;have dV:=dL fC fK;have nX:=dL ck eK;have fd:=dW aH (D l c);rw[hL,show aG aH (D l c)=y.length by simp[y,ab,aG]] at fd;have mU:aH.length=e.length:=h6 _;have n1:y.length<=2*c:=by have:=eK ⊤;simpa[aG,a5] using this
have nq:e.length<=2*(c+1):=by have:=hJ ⊤;simpa[aG,a5] using this
rw[c8 n e,mU] at dV;omega}
have kv:¬aS (F 3 y) (w-10) (x-2) α:=by rwa[<-iR]
have it:HasCohom (F 3 y) (w-10) (x-2):=⟨α,fM,dF,kv⟩
have gV:2*5*(x-2)=2*(w-10)+5*ak y:=by have nU:=g9 k ep;rw[l0];omega
have i1:∀E:aj l (u l c),U l E+1=c->2<=z y E:=by{
cases c with
| zero=>intro E dm;simp at dm
| succ hk=>{
intro E dm;by_contra fj;push Not at fj
interval_cases eO:z y E
{exact gk _ (aX 3 ck) E dm (by rw[bc,eO,ag]) it}
{exact gE (by decide) y ck (ga hk (by omega)) E dm eO (by omega) it}}}
let e1:=aH.filter λd=>decide (d ∉ D l c);let hP:=aH.filter λd=>decide (d∈D l c);have gQ:e1.length=3:=by simpa[e1,z] using hL
obtain⟨cT,c0,cZ,houts_eq⟩:∃cT c0 cZ,e1=[cT,c0,cZ]:=by{
match aU:e1 with
| [cT,c0,cZ]=>exact⟨cT,c0,cZ,rfl⟩
| []=>simp[aU] at gQ
| [_]=>simp[aU] at gQ
| [_,_]=>simp[aU] at gQ
| _::_::_::_::_=>simp[aU] at gQ}
have l9:y.map (A c)=hP:=by{
simp only[y,ab,hP,b1]
have:∀j:ae (u l (c+1)),(j.filter λd=>decide (d∈D l c)).map (A c ∘ S c)=j.filter λd=>decide (d∈D l c):=λj=>by{
induction j with
| nil=>simp
| cons a ce cs=>{
simp only[br];split_ifs with fE
{
simp only[a9,cs,mx];congr 1
ext m;refine av (by simpa[A,az] using (cf fE).symm) (λnz=>by simp[A,S]) m}
{exact cs}}}
exact this aH}
have eE:aH.Perm (cT::c0::cZ::y.map (A c)):=by{
have mH:∀(p:u l (c+1)->Bool) (j:ae (u l (c+1))),j.Perm (j.filter p++j.filter (λJ=>!p J)):=by{
intro p j;induction j with
| nil=>simp
| cons a t fO=>{
cases dA:p a
{
simp only[br,dA,cx,↓reduceIte,nK]
exact(ei.cons a fO).trans nv.symm}
{
simp only[br,dA,↓reduceIte,nO,cx,kJ]
exact ei.cons a fO}}}
have dA:=mH (λd=>decide (d ∉ D l c)) aH;have h1:(aH.filter λd=>!decide (d ∉ D l c))=hP:=by congr 1;funext d;simp
rw[h1,<-l9] at dA;change aH.Perm (e1++y.map (A c)) at dA;rw[houts_eq] at dA;exact dA}
let da (a:u l (c+1)) (a8:a (o c)=1):
 u l (c+1)≃ₗ[l] u l (c+1):={
 toFun:=λT=>T-T (o c)•A c (S c a)
 invFun:=λT=>T+T (o c)•A c (S c a)
 map_add':=λn6 nt=>by ext m;simp[dw];ring
 map_smul':=λdS T=>by ext m;simp[mul_smul];ring
 left_inv:=λT=>by ext m;refine av (by simp[A]) (λj=>by simp[A,S]) m
 right_inv:=λT=>by ext m;refine av (by simp[A]) (λj=>by simp[A,S]) m}
have gx:∀a a8 (T:u l (c+1)),T∈D l c->da a a8 T=T:=λa a8 T H=>by have he:T (o c)=0:=H;simp[da,he]
have gC:∀a a8 (T:u l (c+1)),T∈D l c->(da a a8).symm T=T:=λa a8 T H=>by have he:T (o c)=0:=H;simp[da,he]
have gF:∀a a8,da a a8 a=Z (o c) 1:=λa a8=>by ext m;refine av (by simp[da,a8,A]) (λj=>by simp[da,a8,A,S,b8 (aO j)]) m
have fx:∀a a8 (T:u l (c+1)),(da a a8 T) (o c)=T (o c):=λa a8 T=>by simp[da,A]
have kZ:∀a a8 (db:W l (c+1)),(∀aT,be (db aT)<=9)->ai 9 (Q (da a a8).symm.toLinearMap db)=ai 9 db:=by{
intro a a8 db hh;let s:=(da a a8).symm;let eQ:=A c (S c a)
have kg:∀i:Fin c,aF (q s) (X i.castSucc)=X i.castSucc:=λi=>by rw[<-ec (K:=l) i.castSucc,eS];change V (s (Z i.castSucc 1))=_;rw[gC a a8 _ (by simp[az,b8 (aO i).symm]),ec]
have jf:aF (q s) (X (o c))=X (o c)+a3 aP (V (S c a)):=by{
rw[<-ec (K:=l) (o c),eS];change V (s (Z (o c) 1))=_;have j9:s (Z (o c) 1)=Z (o c) 1+eQ:=by simp[s,da,eQ]
rw[j9,ja,ec];congr 1;simp[eQ,V,bO,A,S,bN,aL,rename_X]}
have jj:∀f:ac (Fin c) l,aF (q s) (a3 aP f)=a3 aP f:=λf=>by{
induction f using fU with
| C dS=>simp[linSubst_C]
| add jN nM a6 bE=>simp[bY,a6,bE]
| mul_X jN i a6=>simp[aL,rename_X,a6,kg]}
have j7:∀f:ac (Fin (c+1)) l,be f<=9->aN 9 (aF (q s) f)=aN 9 f:=by{
intro f g1
have gZ:∀(bG:Fin (c+1)→₀ℕ) (m:ℕ) (cv:ac (Fin (c+1)) l),coeff bG (cv*X (o c)^m)=if m<=bG (o c) then coeff (bG-bn (o c) m) cv else 0:=by{
intro bG m;induction m generalizing bG with
| zero=>intro cv;simp
| succ m kO=>{
intro cv;rw[dH,<-bk,bz _ (X (o c)),gb]
by_cases gS:o c∈bG.support
{
rw[aw gS]
have e2:1<=bG (o c):=np (j2.mp gS);rw[kO]
have kY:(bG-bn (o c) 1:Fin (c+1)→₀ℕ) (o c)=bG (o c)-1:=by rw[f1,fy]
rw[kY]
by_cases iF:m<=bG (o c)-1
{
rw[aw iF,aw (by omega:m+1<=bG (o c))]
congr 1;ext x;by_cases nd:x=o c<;>simp[nd,f1];omega}
{rw[al iF,al (by omega:¬m+1<=bG (o c))]}}
{
rw[al gS]
have n0:bG (o c)=0:=Classical.byContradiction λbX=>gS (j2.mpr bX);rw[al (by omega:¬m+1<=bG (o c))]}}}
have jy:∀(ch:ac (Fin c) l) (cm:Fin (c+1)→₀ℕ),cm (o c)=0->coeff cm (a3 aP ch)=coeff (ax.symm λj:Fin c=>cm j.castSucc) ch:=λch cm lc=>by{
induction ch using lI with
| add n5 nB a6 bE=>simp[bY,a6,bE]
| monomial iw dS=>{
simp only[rename_monomial,dj]
have fE:∀(g5:Fin c→₀ℕ) (j:Fin c),(hZ aP g5) j.castSucc=g5 j:=λg5 j=>by{
induction g5 using Finsupp.induction_linear with
| zero=>simp
| add f ch a6 bE=>rw[Finsupp.mapDomain_add,dq,dq,a6,bE]
| single a b=>{
rw[Finsupp.mapDomain_single]
by_cases mn:a=j<;>simp[mn,b9]}}
have kU:hZ aP iw=cm ↔ iw=ax.symm (λj:Fin c=>cm j.castSucc):=by{
constructor
{
intro cF;ext j
have aU:=DFunLike.congr_fun cF j.castSucc;rw[fE] at aU;simpa using aU}
{
intro cF;ext x
refine av ?_ (λj=>?_) x
{
rw[lc,Finsupp.mapDomain_notin_range]
rintro⟨j,dd⟩;exact aO j dd}
{rw[fE,cF];simp}}}
simp[kU]}}
have jD:f=∑i∈hp 10,a3 aP (aN i f)*X (o c)^i:=by{
ext bG;rw[fQ]
by_cases mj:bG (o c)<10
{
rw[cw (bG (o c))]
{
rw[gZ,aw (dR _),jy _ _ (by simp),bD]
exact au (λch=>coeff ch f) (by{
ext x;have gH:∀(ch:Fin (c+1)->ℕ) (bJ:Fin (c+1)),(ax.symm ch) bJ=ch bJ:=λch bJ=>ao (ax.apply_symm_apply ch) bJ;have gi:∀(ch:Fin c->ℕ) (bJ:Fin c),(ax.symm ch) bJ=ch bJ:=λch bJ=>ao (ax.apply_symm_apply ch) bJ;refine av ?_ (λj=>?_) x
{simp only[gH,gM,f1,fy]}
{simp only[gH,d9,gi,f1,iL,(aO j).symm,↓reduceIte,hr]}})}
{
intro i _ bX;rw[gZ];split_ifs with fh
{
by_contra fd
have gP:=ed (f:=λm:Fin (c+1)→₀ℕ=>m (o c)) (ar.mpr fd);have ez:=fX (aN i f);have nT:(bG-bn (o c) i) (o c)=bG (o c)-i:=by simp
change _<=be _ at gP;omega}
{rfl}}
{intro h1;exact(h1 (ea.mpr mj)).elim}}
{
have cA:coeff bG f=0:=by{by_contra fd;have gP:bG (o c)<=be f:=ed (f:=λm:Fin (c+1)→₀ℕ=>m (o c)) (ar.mpr fd);omega}
rw[cA];symm;refine bo λi c6=>?_;have nQ:i<10:=ea.mp c6;rw[gZ,aw (by omega)];by_contra fd;have gP:(bG-bn (o c) i) (o c)<=be (a3 aP (aN i f)):=ed (f:=λm:Fin (c+1)→₀ℕ=>m (o c)) (ar.mpr fd);have ez:=fX (aN i f);rw[f1,fy] at gP;omega}}
rw[jD,bN,d2,cw 9]
{
rw[aL,jj,de,jf]
rw[add_pow,bt,d2,cw 9]
{
rw[Nat.choose_self,gN,ej,ci,Nat.cast_one,ci]
ext α;rw[<-jD,bD,gZ,aw (by simp),jy _ _ (by simp),bD,bD]
exact au (λch=>coeff ch f) (by{
ext x;have gH:∀(ch:Fin (c+1)->ℕ) (bJ:Fin (c+1)),(ax.symm ch) bJ=ch bJ:=λch bJ=>ao (ax.apply_symm_apply ch) bJ;have gi:∀(ch:Fin c->ℕ) (bJ:Fin c),(ax.symm ch) bJ=ch bJ:=λch bJ=>ao (ax.apply_symm_apply ch) bJ;refine av ?_ (λj=>?_) x
{simp only[gH,gM,f1,fy]}
{simp only[gH,d9,gi,f1,iL,(aO j).symm,↓reduceIte,hr]}})}
{
intro i c6 bX;have mL:i<9:=by simp at c6;omega
apply im;have nj:=f6 (a3 aP (aN 9 f)) (X (o c)^i*a3 aP (V (S c a))^(9-i)*(ii 9 i:ac (Fin (c+1)) l));have mB:=f6 (X (o c)^i*a3 aP (V (S c a))^(9-i)) (ii 9 i:ac (Fin (c+1)) l);have ms:=f6 (X (o c)^i:ac (Fin (c+1)) l) (a3 aP (V (S c a))^(9-i));have kw:=fX (aN 9 f);refine ia (bM nj (h7 kw (bM mB (m8 ms _)))) ?_;have a6:be (X (o c)^i:ac (Fin (c+1)) l)<=i:=jO i;have bE:be (a3 aP (V (S c a))^(9-i))<=0:=lO (fX _) _
have dV:be (ii 9 i:ac (Fin (c+1)) l)<=0:=by rw[show (ii 9 i:ac (Fin (c+1)) l)=C (ii 9 i:l) by simp];exact jm _
omega}
{intro aU;simp at aU}}
{
intro i c6 bX;have mL:i<9:=by simp at c6;omega
rw[aL,jj,de,jf];apply im
calc be (a3 aP (aN i f)*(X (o c)+a3 aP (V (S c a)))^i)
_<=be (a3 aP (aN i f))+be ((X (o c)+a3 aP (V (S c a)))^i):=f6 _ _
_<=0+i:=by{
refine h7 (fX _) ?_
exact bM (iW _ i) (by{
have a6:=ki (X (o c):ac (Fin (c+1)) l) (a3 aP (V (S c a)));have bE:be (X (o c):ac (Fin (c+1)) l)<=1:=by simpa using jO 1
have dV:=fX (V (S c a));have fG:be (X (o c)+a3 aP (V (S c a)))<=1:=by omega
exact bM (nk i fG) (by simp)})}
_<9:=by omega}
{intro aU;simp at aU}}
have i3:∀(K:an (Fin (c+1))) (I:an (Fin c)),aV (q s) K (insert (o c) (I.map am))=if K=insert (o c) (I.map am) then 1 else 0:=by{
intro K I
have lu:o c ∉ K->∀aT,o c∈aT->aV (q s) K aT=0:=λlA=>by{
have hK:∀(j:ae (u l (c+1))) (cd:W l (c+1)),(∀J∈j,J∈D l c)->(∀aT,o c∈aT->cd aT=0)->∀aT,o c∈aT->bm j cd aT=0:=by{
intro j;induction j with
| nil=>intro cd _ cM;exact cM
| cons J ce cs=>{
intro cd dd cM aT ex;simp only[bm,i8,G,aJ];have ht:J (o c)=0:=dd J (by simp);refine bo λi _=>?_
by_cases dB:i=o c
{rw[dB,ht,bH,cq]}
{
simp only[N];split_ifs with c6
{rw[show gR G cd ce=bm ce cd from rfl,cs cd (λbC b6=>dd bC (by simp[b6])) cM (aT.erase i) (a2.mpr ⟨Ne.symm dB,ex⟩),ag,ag]}
{simp}}}}
exact hK _ (b7 _ _) (λbC b6=>by obtain⟨i,c6,rfl⟩:=ba.mp b6;have mw:i∈K:=(gI (.<=·)).mp c6;have dB:i≠o c:=λcF=>lA (cF ▸ mw);change s (Z i 1)∈D l c;rw[gC a a8 _ (by simp[az,b8 dB.symm])];simp[az,b8 dB.symm]) (λaT ex=>by simp[b7,show aT≠∅ from λcF=>by rw[cF] at ex;simp at ex])}
by_cases hT:o c∈K
{
have jB:K.sort (.<=·)=(K.erase (o c)).sort (.<=·)++[o c]:=by{
refine ei.eq_of_pairwise' (gA _ _) ?_ ?_
{
refine List.pairwise_append.mpr ⟨gA _ _,List.pairwise_singleton _ _,λJ cI bC b6=>?_⟩
have:=kD.mp b6;subst this;exact k6 J}
{
refine(iD _ _).trans ?_
have lR:((K.erase (o c)).toList++[o c]).Nodup:=List.nodup_append.mpr ⟨kj _,List.nodup_singleton _,λJ cI bC b6 cF=>by rw[kD.mp b6] at cF;subst cF;exact(a2.mp (kA.mp cI)).1 rfl⟩
have kE:K.toList.Perm ((K.erase (o c)).toList++[o c]):=(jY (kj K) lR).mpr λJ=>by{
simp only[kA,di,kD,a2]
by_cases cI:J=o c
{subst cI;simp[hT]}
{simp[cI]}}
exact kE.trans ((iD _ _).symm.append_right _)}}
have js:∀(gX ho:ae (u l (c+1))) (cd:W l (c+1)),bm (gX++ho) cd=bm gX (bm ho cd):=λgX ho cd=>by induction gX with | nil=>rfl | cons J ce cs=>simp[bm,cs]
have mf:aV (q s) K=bm (((K.erase (o c)).sort (.<=·)).map λi=>Z i (1:l)) (G (Z (o c) 1+eQ) (b7 _ _)):=by{
unfold aV;rw[jB,eH,js];congr 1
{
refine g7 λi c6=>?_
have dB:i≠o c:=(a2.mp ((gI (.<=·)).mp c6)).1;exact gC a a8 _ (by simp[az,b8 dB.symm])}
{simp[bm,s,da,eQ]}}
have m3:G (Z (o c) 1+eQ) (b7 l (c+1))=G (Z (o c) 1) (b7 _ _)+G eQ (b7 _ _):=d0 _ _ _
have jL:∀aT,o c∈aT->bm (((K.erase (o c)).sort (.<=·)).map λi=>Z i (1:l)) (G eQ (b7 _ _)) aT=0:=by{
have hK:∀(j:ae (u l (c+1))) (cd:W l (c+1)),(∀J∈j,J∈D l c)->(∀aT,o c∈aT->cd aT=0)->∀aT,o c∈aT->bm j cd aT=0:=by intro j;induction j with
| nil=>intro cd _ cM;exact cM
| cons J ce cs=>{
intro cd dd cM aT ex;simp only[bm,i8,G,aJ];have ht:J (o c)=0:=dd J (by simp);refine bo λi _=>?_
by_cases dB:i=o c
{rw[dB,ht,bH,cq]}
{
simp only[N];split_ifs with c6
{rw[show gR G cd ce=bm ce cd from rfl,cs cd (λbC b6=>dd bC (by simp[b6])) cM (aT.erase i) (a2.mpr ⟨Ne.symm dB,ex⟩),ag,ag]}
{simp}}}
exact hK _ _ (λbC b6=>by{
obtain⟨i,c6,rfl⟩:=ba.mp b6;have dB:i≠o c:=(a2.mp ((gI (.<=·)).mp c6)).1
simp[az,b8 dB.symm]}) (λaT ex=>by{
simp only[G,bO,eQ,show A c (S c a) (o c)=0 by simp[A],
cq,bH,aW,aJ]
refine bo λi _=>?_;change C _*N i.castSucc (b7 _ _) aT=0;simp only[N];split_ifs with c6
{simp[b7,show aT.erase i.castSucc≠∅ from λcF=>by have:o c∈aT.erase i.castSucc:=a2.mpr ⟨(aO i).symm,ex⟩;rw[cF] at this;simp at this]}
{simp}})}
have jQ:∀(j:ae (u l (c+1))) (fN gg:W l (c+1)),bm j (fN+gg)=bm j fN+bm j gg:=λj fN gg=>by induction j with | nil=>rfl | cons J ce cs=>change G J (bm ce (fN+gg))=G J (bm ce fN)+G J (bm ce gg);rw[cs,cG]
rw[mf,m3,jQ,bj,jL _ (cD _ _),aW]
have kX:bm (((K.erase (o c)).sort (.<=·)).map λi=>Z i (1:l)) (G (Z (o c) 1) (b7 _ _))=aV LinearMap.id K:=by unfold aV;rw[jB,eH,js];simp[bm]
rw[kX,kL]
by_cases j3:K=insert (o c) (I.map am)<;>simp[j3,gU]}
{rw[lu hT _ (cD _ _),al (λcF=>hT (by rw[cF];exact cD _ _))]}}
funext I;simp only[ai];congr 1
rw[show Q (q s) db (insert (o c) (I.map am))=∑K:an (Fin (c+1)),aF (q s) (db K)*aV (q s) K (insert (o c) (I.map am)) by{simp[Q,O,aJ]}]
rw[cw (insert (o c) (I.map am))]
{rw[i3,aw rfl,ci];exact j7 _ (hh _)}
{intro K _ bX;rw[i3,al bX,ag]}
{intro aU;simp at aU}}
have hA:∀(bZ b0 bg:u l (c+1)),aH.Perm (bZ::b0::bg::y.map (A c))->(houts:bZ ∉ D l c/\b0 ∉ D l c/\bg ∉ D l c)->(let dx:=bZ (o c);let dU:=b0 (o c);let dD:=bg (o c)
 let bv:=dx⁻¹•bZ;let dl:=dU⁻¹•b0;let dc:=dD⁻¹•bg;let a8:bv (o c)=1:=by simp[bv,dx,b4 (by simpa[dx,az] using houts.1:dx≠0)]
 let s:=da bv a8
 let p:=S c (s dl);let cv:=S c (s dc);(p ∉ aZ y\/cv ∉ aZ y)/\(∃e6∈Y (F 3 y) (w-10) (x-2),M e6=0/\
 (∃bG∈Y (F 3 y) (w-10) (x-3),α=e6+M bG)/\
 jq y (w-10) (x-2) p cv e6))->
 ∃db∈Y (v::F 3 e) w (x-1),M db=0/\ai 9 (Q (q n) db)=α/\(∀E:aj l (u l (c+1)),U l E+1=c+1->E≠k->∀I,aq E (w-(x-1)+1-z (F 3 e) E) (db I)):=by{
intro bZ b0 bg dT ⟨fp,fr,ff⟩ i4;have e9:bZ (o c)≠0:=by simpa[az] using fp
have el:b0 (o c)≠0:=by simpa[az] using fr
have d3:bg (o c)≠0:=by simpa[az] using ff
let bv:=(bZ (o c))⁻¹•bZ;let dl:=(b0 (o c))⁻¹•b0;let dc:=(bg (o c))⁻¹•bg;have a8:bv (o c)=1:=by simp[bv,b4 e9]
have mo:dl (o c)=1:=by simp[dl,b4 el]
have ks:dc (o c)=1:=by simp[dc,b4 d3]
let s:=da bv a8;let J:u l (c+1):=Z (o c) 1;let p:=S c (s dl);let cv:=S c (s dc);let bC:=J+A c p;let T:=J+A c cv;let bV:=J::bC::T::y.map (A c);dsimp only at i4;obtain⟨hu,e6,g8,ij,⟨bG,hQ,fF⟩,hint⟩:=i4
have mF:s dl=bC:=by ext m;refine av (by simp[bC,J,A,s,fx,mo]) (λj=>by simp[bC,J,A,p,S,b8 (aO j)]) m
have m4:s dc=T:=by ext m;refine av (by simp[T,J,A,s,fx,ks]) (λj=>by simp[T,J,A,cv,S,b8 (aO j)]) m
have jh:∀E:aj l (u l (c+1)),z (F 3 bV) E=z (F 3 (aH.map (q s))) E:=λE=>by{
simp only[bc];congr 1;have mc:=((dT.map (q s)).filter (λd=>decide (d ∉ E))).length_eq;simp only[z];rw[mc]
simp only[bV,a9,z,br,show ((q s) bZ)=bZ (o c)•J by change da bv a8 bZ=bZ (o c)•Z (o c) 1;rw[<-gF bv a8];simp[bv,c5,bu,es e9],
 show (q s) b0=b0 (o c)•bC by change s b0=_;rw[<-mF];simp[s,dl,c5,bu,es el],
 show (q s) bg=bg (o c)•T by change s bg=_;rw[<-m4];simp[s,dc,c5,bu,es d3],
 show (y.map (A c)).map (q s)=y.map (A c) by{rw[b1];exact g7 λd _=>gx bv a8 _ (by simp[az,A])}]
have eB:∀(t:l),t≠0->∀(d:u l (c+1)),t•d∈E ↔ d∈E:=λt fH d=>
 ⟨λaU=>by simpa[bu,b4 fH] using ay E t⁻¹ aU,λaU=>ay E t aU⟩
simp only[eB _ e9,eB _ el,eB _ d3]
by_cases dC:J∈E<;>by_cases j0:bC∈E<;>by_cases kM:T∈E<;>
 simp[dC,j0,kM]}
have nG:∀ek ew,Y (F 3 bV) ek ew=Y (F 3 (aH.map (q s))) ek ew:=λek ew=>by{
have kc:∀d∈bV,d≠0:=by{
intro d L;simp only[bV,c1] at L;rcases L with rfl | rfl | rfl | L
{exact λH=>by have:=ao H (o c);simp[J] at this}
{exact λH=>by have:=ao H (o c);simp[bC,J,A] at this}
{exact λH=>by have:=ao H (o c);simp[T,J,A] at this}
{obtain⟨eY,eI,rfl⟩:=ba.mp L;exact λH=>ck eY eI (by ext j;simpa[A] using ao H j.castSucc)}}
have m0:∀d∈aH.map (q s),d≠0:=λd L H=>by obtain⟨eY,eI,rfl⟩:=ba.mp L;exact fC eY eI (s.injective (by simpa using H))
ext cd;rw[bL _ (aX 3 kc),bL _ (aX 3 m0)];simp only[jh]}
have k1:∀(eN:ae (u l c)),(∀d∈eN,d≠0)->∀ek ew,HasCohom (F 3 eN) ek ew->2*5*ew<=2*ek+5*ak eN:=du;obtain⟨iy,iH,jS,_,lU,iX⟩:=nh y ck eK gV k1 p cv hu g8 ij hint;have jG:(w-10)+10=w:=by omega
have ko:(x-2)+1=x-1:=by omega
rw[jG,ko] at iH iX
have ix:∀d∈F 3 bV,d≠0:=aX 3 λd L=>by{
simp only[bV,c1] at L;rcases L with rfl | rfl | rfl | eI
{exact λH=>by have:=ao H (o c);simp[J] at this}
{exact λH=>by have:=ao H (o c);simp[bC,J,A] at this}
{exact λH=>by have:=ao H (o c);simp[T,J,A] at this}
{obtain⟨eY,mM,rfl⟩:=ba.mp eI;exact λH=>ck eY mM (by ext j;simpa[A] using ao H j.castSucc)}}
have lr:ab (F 3 bV)=F 3 y:=by{
rw[dY];congr 1
simp only[bV,ab,br,show J ∉ D l c by simp[J,az],
 show bC ∉ D l c by simp[bC,J,A,az],
 show T ∉ D l c by simp[T,J,A,az],
 c3,cx,↓reduceIte]
induction y with
| nil=>simp
| cons d ce cs=>rw[a9,br,aw (by simp[az,A]),a9,show S c (A c d)=d by ext j;simp[S,A],cs]}
have eD:z (F 3 bV) (D l c)=9:=by{
rw[bc];simp only[bV,aI,show J ∉ D l c by simp[J,az],
 show bC ∉ D l c by simp[bC,J,A,az],
 show T ∉ D l c by simp[T,J,A,az],↓reduceIte]
have:∀ce:ae (u l c),z (ce.map (A c)) (D l c)=0:=λce=>by induction ce with | nil=>simp[bS] | cons d ce cs=>rw[a9,aI,aw (by simp[az,A]),aQ,cs]
rw[this]}
have jJ:∃cm∈Y (J::F 3 bV) w (x-1),M cm=0/\ai 9 cm=M bG/\(∀E:aj l (u l (c+1)),U l E+1=c+1->E≠D l c->∀I,aq E (w-(x-1)+1-z (F 3 bV) E) (cm I)):=by{
by_cases lz:x=2\/w<x-1
{
refine⟨0,ap _,a7,?_,λ_ _ _ _=>ap _⟩
have nb:bG=0:=hQ.2.2 (by have:=g9 k ep;rcases lz with rfl | fj<;>omega);rw[nb,a7];funext I;simp[ai,aY]}
{
obtain⟨bg,nm,hM⟩:=fW (F 3 bV)
rw[eD] at hM;let B:=O (aK (F 3 bV) (D l c)) (P bG);let fv:=bg⁻¹•N (o c) B;let cm:=-M fv;have go:=fB (F 3 bV) ix (w-10) (x-3) bG (by rwa[lr]);have h0:3<=x:=by have:=g9 k ep;omega
have nD:10<=w:=fL
have l6:ca (x-2) fv:=λI e3=>by{
change bg⁻¹•(if o c∈I then C (ah l (o c) (I.erase (o c)))*B (I.erase (o c)) else 0)=0
by_cases dd:o c∈I
{rw[aw dd,show B (I.erase (o c))=0 from go.1 _ (λfd=>e3 (by have a6:=cS dd;have bE:1<=I.card:=eb.mpr ⟨_,dd⟩;omega)),ag,cb]}
{rw[al dd,cb]}}
have jH:∀I,(fv I).IsHomogeneous (w-(x-2)):=λI=>by{
change (bg⁻¹•(if o c∈I then C (ah l (o c) (I.erase (o c)))*B (I.erase (o c)) else 0)).IsHomogeneous (w-(x-2))
by_cases dd:o c∈I
{
rw[aw dd]
by_cases iK:(I.erase (o c)).card=x-3
{
have iV:=go.2.2.1 (I.erase (o c)) iK
rw[eD] at iV;rw[dt,show w-(x-2)=w-10+9-(x-3) by have:=fL;omega];simpa only[aQ] using (b5 _ bg⁻¹).mul ((b5 _ _).mul iV)}
{rw[show B (I.erase (o c))=0 from go.1 _ iK,ag,cb];exact a1 _ _ _}}
{rw[al dd,cb];exact a1 _ _ _}}
have ld:∀I,be (fv I)<=9:=λI=>by{
change be (bg⁻¹•(if o c∈I then C (ah l (o c) (I.erase (o c)))*B (I.erase (o c)) else 0))<=9
by_cases dd:o c∈I
{
rw[aw dd]
have ez:=iG (go.2.2.2.1 (I.erase (o c)));rw[eD] at ez;exact bM (lV _ _) (bM (iP _ _) ez)}
{rw[al dd,cb,hn];omega}}
have mQ:∀E dm bX I,aq E (w-(x-2)+1-z (F 3 bV) E) (fv I):=λE dm bX I=>by{
change aq E _ (bg⁻¹•(if o c∈I then C (ah l (o c) (I.erase (o c)))*B (I.erase (o c)) else 0))
by_cases dd:o c∈I
{
rw[aw dd]
have eO:=go.2.2.2.2.1 E dm bX (I.erase (o c));rw[eD] at eO;rw[dt];exact bd E (by have:=fL;have:=h0;omega) (bh E _ (bh E _ eO))}
{rw[al dd,cb];exact ap _}}
have ip:∀E dm bX I,aq E (w-(x-1)+1-z (F 3 bV) E) (cm I):=λE dm bX I=>by{
refine bP _ ?_;simp only[M,aJ];refine bq _ λi _=>?_;change aq E _ (if i∈I then C (ah l i (I.erase i))*aA i (fv (I.erase i)) else 0)
by_cases c6:i∈I
{
rw[aw c6]
exact bh E _ (bd E (by omega) (i7 E i (mQ E dm bX _)))}
{rw[al c6];exact ap _}}
have me:ca (x-1) cm:=λI e3=>by{
simp only[cm,cz,M,aJ];rw[bo λi _=>by simp only[N];split_ifs with c6;rw[l6 _ (by have:=cS c6;omega),bH,ag];rfl]
simp}
have lq:cm∈Y (J::F 3 bV) w (x-1):=by{
have lQ:∀d∈J::F 3 bV,d≠0:=by{
intro d L;rcases c1.mp L with rfl | L
{exact λH=>by have:=ao H (o c);simp[J] at this}
{exact ix d L}}
rw[bL _ lQ];refine⟨me,λnE=>by have:=fL;have:=g9 k ep;omega,λI e3=>⟨?_,λE dm=>?_⟩⟩
{
simp only[cm,cz,M,aJ]
exact IsHomogeneous.neg (IsHomogeneous.sum _ _ _ λi _=>by{
simp only[N];split_ifs with c6
{convert (b5 _ _).mul (gu i (jH _)) using 2;have:=fL;have:=h0;omega}
{exact a1 _ _ _}})}
{
by_cases gc:E=D l c
{
rw[gc,aI,al (by simp[J,az]),eD]
have kk:(cm I).IsHomogeneous (w-(x-1)):=by{
simp only[cm,cz,M,aJ]
exact IsHomogeneous.neg (IsHomogeneous.sum _ _ _ λi _=>by{
simp only[N];split_ifs with c6
{convert (b5 _ _).mul (gu i (jH _)) using 2;have:=fL;have:=h0;omega}
{exact a1 _ _ _}})}
have nN:be (cm I)<=9:=by{
simp only[cm,cz,M,aJ];refine bM (l4 _) (l5 _ _ λi _=>?_);simp only[N];split_ifs with c6
{exact bM (iP _ _) (bM (j1 i _) (ld _))}
{simp[hn]}}
rw[cy];apply (cn _ _ _).mpr;intro d7 fR;have gr:=kk (ar.mp fR);have kB:=ed (f:=λm:Fin (c+1)→₀ℕ=>m (o c)) fR;rw[bf,bp _ _ (λ_=>rfl),bO] at gr;have:∑bJ:Fin c,d7 bJ.castSucc+d7 (o c)=w-(x-1):=by simpa using gr
have i5:∑bJ∈af.filter (λbJ:Fin (c+1)=>bJ.val<c),d7 bJ=∑bJ:Fin c,d7 bJ.castSucc:=cE (λbJ eB=>⟨bJ.val,(ad.mp eB).2⟩) (λ_ _=>aB _) (λ_ _ _ _ aU=>Fin.ext (by simpa using au (Fin.val:Fin c->ℕ) aU)) (λj _=>⟨j.castSucc,by simp[j.2],rfl⟩) (λ_ _=>rfl);change d7 (o c)<=be (cm I) at kB;rw[i5];omega}
{rw[aI];exact bd E (by split_ifs<;>omega) (ip E dm gc I)}}}
have mZ:ai 9 cm=M bG:=by{
have a6:cm=N (o c) (M (bg⁻¹•B)):=by funext I;simp only[cm,fv,cz,bU,f8,eX,N,bi];split_ifs<;>simp[dt]<;>ring
have bE:M (bg⁻¹•B)=O (aK (F 3 bV) (D l c)) (P (bg⁻¹•M bG))+bg⁻¹•(∑i:Fin (c+1),N i (O (aA i (aK (F 3 bV) (D l c))) (P bG))):=by rw[bU,fJ,e8,cU,et (bg⁻¹•∑i:Fin (c+1),_)];refine congrArg₂ (.+·) ?_ rfl;funext aT;simp[O,P,bs,<-ds];split_ifs<;>ring
rw[a6,bE,eJ,show∀f ch,ai 9 (f+ch)=ai 9 f+ai 9 ch from λf ch=>funext λI=>by simp[ai,fa,eC],jA,show aC 9 (O (aK (F 3 bV) (D l c)) (P (bg⁻¹•M bG)))=bg•(bg⁻¹•M bG) from funext λI=>by simp only[aC,O,fb,bi];rw[show (9:ℕ)=9+0 from rfl,en (by rw[<-eD];exact eo _ _) (λm e2=>dP (cC _ m e2)),hM,eZ,aw rfl,<-dt],
 show bg•(bg⁻¹•M bG)=M bG by rw[bu,es nm,bI]]
have H:ai 9 (N (o c) (bg⁻¹•∑i:Fin (c+1),N i (O (aA i (aK (F 3 bV) (D l c))) (P bG))))=0:=by{
funext I;simp only[ai,aM,N,cD,↓reduceIte,bi,aJ];rw[dX (show o c ∉ I.map am by simp[aO]),dt];rw[cO,cO,d2,bo]
{simp}
{
intro i _;split_ifs with c6
{
rw[cO]
have m9:be (aA i (aK (F 3 bV) (D l c)))<=8:=by{
by_cases dB:i=o c
{subst dB;exact bM (lo _) (by have mq:=iG (eo (F 3 bV) (D l c));rw[eD] at mq;omega)}
{
have ey:aN 9 (aA i (aK (F 3 bV) (D l c)))=0:=by{obtain⟨j,rfl⟩:∃j:Fin c,i=j.castSucc:=⟨⟨i.val,f9 (k9 i) (λli=>dB (Fin.ext li))⟩,Fin.ext rfl⟩;rw[gn,hM,hs]}
have nI:be (aA i (aK (F 3 bV) (D l c)))<=9:=bM (j1 i _) (by rw[<-eD];exact iG (eo _ _))
exact Nat.le_of_lt_succ (by{
by_contra lJ;push Not at lJ;have:be (aA i (aK (F 3 bV) (D l c)))=9:=by omega
exact lh this (by omega) ey})}}
have n9:be (aA i (aK (F 3 bV) (D l c))*P bG ((I.map am).erase i))<=8:=by{
calc _<=be _+be _:=f6 _ _
_<=8+0:=h7 m9 (by{
unfold P;split_ifs
{simp[hn]}
{exact fX _}})
_=8:=rfl}
dsimp[O];rw[im (by omega),ag]}
{rw[aY]}}}
rw[H,aW]}
exact⟨cm,lq,by simp[cm,cc,d4],mZ,ip⟩}}
obtain⟨cm,hd,hg,kQ,lv⟩:=jJ;let eF:=iy+cm;have g0:eF∈Y (J::F 3 bV) w (x-1):=aE _ iH hd;have mI:M eF=0:=by rw[b2,jS,hg,aW]
have lK:ai 9 eF=α:=by rw[show ai 9 eF=ai 9 iy+ai 9 cm by funext I;simp[eF,ai,fa,eC],lU,kQ,fF]
have mA:∀E:aj l (u l (c+1)),U l E+1=c+1->E≠D l c->∀I,aq E (w-(x-1)+1-z (F 3 bV) E) (eF I):=λE dm bX I=>
 aE _ (iX E dm bX I) (lv E dm bX I)
have hh:∀aT,be (eF aT)<=9:=λaT=>by{
by_cases jg:aT.card=x-1
{
have mX:=aR _ _ (g0.2.1 aT)
have f0:=bx (J::F 3 bV) (w-(x-1)) (D l c) (g0.2.1 aT);rw[show c+1-U l (D l c)=1 by rw[bR];omega,aI,al (by simp[J,az]),eD,cy] at f0;have lb:=(cn _ _ _).mp f0;refine ee λd7 fR=>?_;have fh:=lb d7 fR;have gr:=mX (ar.mp fR);rw[bf,bp _ _ (λ_=>rfl),bO] at gr;have i5:∑bJ∈af.filter (λbJ:Fin (c+1)=>bJ.val<c),d7 bJ=∑bJ:Fin c,d7 bJ.castSucc:=cE (λbJ eB=>⟨bJ.val,(ad.mp eB).2⟩) (λ_ _=>aB _) (λ_ _ _ _ aU=>Fin.ext (by simpa using au (Fin.val:Fin c->ℕ) aU)) (λj _=>⟨j.castSucc,by simp[j.2],rfl⟩) (λ_ _=>rfl);have:∑bJ:Fin c,d7 bJ.castSucc+d7 (o c)=w-(x-1):=by simpa using gr
omega}
{rw[g0.1 aT jg];simp[hn]}}
let eW:=Q (q s.symm) eF;have nH:ai 9 eW=α:=by rw[kZ bv a8 eF hh,lK]
have mg:M eW=0:=by rw[cj,mI,cL]
have jn:∀E:aj l (u l (c+1)),U l E+1=c+1->E≠D l c->∀I,aq E (w-(x-1)+1-z (F 3 aH) E) (eW I):=λE dm bX I=>by{
let fu:=E.map (q s);have m2:U l fu+1=c+1:=by rwa[cW]
have mD:fu≠D l c:=λeL=>bX (by{
ext T;refine⟨λH=>?_,λH=>?_⟩
{
have:s T∈D l c:=by rw[<-eL];exact⟨T,H,rfl⟩
have cA:(s T) (o c)=0:=this;rwa[fx bv a8] at cA}
{
have je:s T∈D l c:=by rw[show s T=T from gx bv a8 T H];exact H
rw[<-eL] at je;obtain⟨f2,e4,ef⟩:=je;exact s.injective ef ▸ e4}})
have ih:=jR s.symm (mA fu m2 mD)
have kx:z (F 3 bV) fu=z (F 3 aH) E:=by rw[jh fu,bc,bc,bw s aH E]
have e3:=ih I;rwa[show fu.map (q s.symm)=E by ext T;simp[fu],kx] at e3}
have lg:eW∈Y (Z (o c) 1::F 3 aH) w (x-1):=by{
have m6:∀d∈Z (o c) 1::F 3 aH,d≠0:=by{
intro d L;rcases c1.mp L with rfl | L
{exact λH=>by have:=ao H (o c);simp[nx] at this}
{exact aX 3 fC d L}}
rw[bL _ m6]
have gT:eW∈Y (s.symm J::F 3 (bV.map (q s.symm))) w (x-1):=by have:=bW (q s.symm) s.symm.surjective (J::F 3 bV) w (x-1) g0;rw[a9,bT] at this;exact this
refine⟨gT.1,gT.2.2,λI e3=>⟨aR _ _ (gT.2.1 I),λE dm=>?_⟩⟩
by_cases gc:E=D l c
{
rw[gc,aI,al (by simp[az]),bc,hL]
have f0:=bx _ _ (D l c) (gT.2.1 I);have mJ:s.symm J ∉ D l c:=by simp[s,J,da,az,A]
have ll:z (s.symm J::F 3 (bV.map (q s.symm))) (D l c)=10:=by{
rw[aI,al mJ]
have nr:(D l c).map (q s)=D l c:=by ext T;exact⟨λ⟨f2,e4,ef⟩=>by rw[<-ef];change s f2∈D l c;rw[gx bv a8 f2 e4];exact e4,λH=>⟨T,H,gx bv a8 T H⟩⟩
have jT:(D l c).map (q s.symm)=D l c:=by ext T;exact⟨λ⟨bC,b6,cF⟩=>by rw[<-cF];change s.symm bC∈D _ _;rw[gC bv a8 bC b6];exact b6,λH=>⟨T,H,gC bv a8 T H⟩⟩
rw[<-jT,bc,bw s.symm bV (D l c),<-bc,eD]}
rw[ll,bR] at f0;exact bd _ (by omega) f0}
{rw[aI];exact bd E (by split_ifs<;>omega) (jn E dm gc I)}}
refine⟨Q (q n.symm) eW,?_,?_,?_,?_⟩
{
have:=bW (q n.symm) n.symm.surjective _ w (x-1) lg
have kR:n.symm (Z (o c) 1)=v:=by rw[<-eh];simp
rw[show (Z (o c) 1::F 3 aH).map (q n.symm)=v::F 3 e by rw[a9,hE,kR];congr 1;simp only[aH];rw[<-bT,b1];congr 1;simp[cK,gW,jo]] at this;exact this}
{rw[cj,mg,cL]}
{rwa[show Q (q n) (Q (q n.symm) eW)=eW from cY n.symm eW]}
{
intro E dm bX I
have ih:=jR n.symm (jn (E.map (q n)) (by rwa[cW]) (λcF=>bX (by rw[<-cX] at cF;exact Submodule.map_injective_of_injective n.injective cF)));have e3:=ih I;rwa[show (E.map (q n)).map (q n.symm)=E by ext T;simp,<-bT,bw n (F 3 e) E] at e3}}
have my:∀aT:aj l (u l c),a0 y aT->a0 e ((aT.map (A c)).map (q n.symm)):=λaT ex=>by{
have jz:=gj ex
have f7:aG e ((aT.map (A c)).map (q n.symm))=aG aH (aT.map (A c)):=by have cA:=er n.symm aH (aT.map (A c));rw[show aH.map (q n.symm)=e by simp[aH,b1,cK,gW,jo]] at cA;exact cA
simp only[a0] at jz ⊢;rw[f7,cW];exact jz}
have dr:cT ∉ D l c/\c0 ∉ D l c/\cZ ∉ D l c:=⟨cf (co.mp (by rw[houts_eq];simp:cT∈e1)).2,cf (co.mp (by rw[houts_eq];simp:c0∈e1)).2,cf (co.mp (by rw[houts_eq];simp:cZ∈e1)).2⟩
have iO:∀(bZ b0 bg:u l (c+1)),aH.Perm (bZ::b0::bg::y.map (A c))->(houts:bZ ∉ D l c/\b0 ∉ D l c/\bg ∉ D l c)->
let a8:((bZ (o c))⁻¹•bZ) (o c)=1:=by simp[b4 (by simpa[az] using houts.1:bZ (o c)≠0)]
let s:=da ((bZ (o c))⁻¹•bZ) a8
S c (s ((b0 (o c))⁻¹•b0))≠0\/S c (s ((bg (o c))⁻¹•bg))≠0:=by{
intro bZ b0 bg dT ⟨fp,fr,ff⟩;dsimp only;by_contra jw;push Not at jw;rcases jw with⟨fI,hf⟩
have e9:bZ (o c)≠0:=by simpa[az] using fp
have el:b0 (o c)≠0:=by simpa[az] using fr
have d3:bg (o c)≠0:=by simpa[az] using ff
let bv:=(bZ (o c))⁻¹•bZ;have a8:bv (o c)=1:=by simp[bv,b4 e9]
let s:=da bv a8;let J:u l (c+1):=Z (o c) 1
have mt:s ((b0 (o c))⁻¹•b0)=J:=by ext m;refine av (by simp[s,J,fx,b4 el]) (λj=>by simpa[J,S,b8 (aO j)] using ao fI j) m
have m7:s ((bg (o c))⁻¹•bg)=J:=by ext m;refine av (by simp[s,J,fx,b4 d3]) (λj=>by simpa[J,S,b8 (aO j)] using ao hf j) m
let fs:aj l (u l (c+1)):=cp l {bv};have kI:bZ∈fs:=by rw[show bZ=bZ (o c)•bv by simp[bv,bu,es e9]];exact ay _ _ (cl rfl)
have mv:b0∈fs:=by have:(b0 (o c))⁻¹•b0=bv:=s.injective (by rw[mt,gF bv a8]);rw[show b0=b0 (o c)•bv by rw[<-this,bu,es el,bI]];exact ay _ _ (cl rfl)
have lB:bg∈fs:=by have:(bg (o c))⁻¹•bg=bv:=s.injective (by rw[m7,gF bv a8]);rw[show bg=bg (o c)•bv by rw[<-this,bu,es d3,bI]];exact ay _ _ (cl rfl)
have nR:3<=aG aH fs:=by have dA:=(dT.filter (λd=>decide (d∈fs))).length_eq;simp only[aG] at dA ⊢;rw[dA];simp[kI,mv,lB]
have g3:U l fs=1:=gy (λH=>by have:=ao H (o c);simp[a8] at this);have:=fK fs;rw[g3] at this;omega}
rcases jV with no |⟨dv,iz,nw,hS,hm,mR⟩
{
have jt:aZ y=⊥:=ft.mpr λT H=>by have fh:=dE (my _ (fA ck eK));rw[no] at fh;have cA:A c T=0:=n.symm.injective (by simpa using fh ⟨A c T,⟨T,H,rfl⟩,rfl⟩);ext j;simpa[A] using ao cA j.castSucc
refine hA cT c0 cZ eE dr ?_;dsimp only;have ni:U l (⊤:aj l (u l c))=c:=by rw[bF,a5]
have hq:=iO cT c0 cZ eE dr;refine⟨by rw[jt];simpa using hq,α,fM,dF,⟨0,ap _,by simp[a7]⟩,?_⟩;exact(kP c (λhi m5=>ga hi (by omega)) c c (dR c) y ck eK i1 (w-10) (x-2) gV ⊤ ni (Or.inl ⟨rfl,jt⟩)).1 α fM dF _ trivial _ trivial}
{
let a4:=dv.map (q n);have gd:a0 aH a4:=by simp only[a0] at iz ⊢;rw[er,cW];exact iz
have ju:∀cP,a0 aH cP->cP≠⊥->cP<=a4->cP=a4:=λcP gK hC fZ=>by{
have cA:=mR (cP.map (q n.symm)) (by{
have f7:aG e (cP.map (q n.symm))=aG aH cP:=by have a6:=er n.symm aH cP;rw[show aH.map (q n.symm)=e by simp[aH,b1,cK,gW,jo]] at a6;exact a6
simp only[a0] at gK ⊢;rw[f7,cW];exact gK}) (λgD=>hC ((ma cP).mpr λT H=>n.symm.injective (by have:=(ma _).mp gD (n.symm T) ⟨T,H,rfl⟩;simpa using this))) (λT H=>by obtain⟨bC,b6,rfl⟩:=H;obtain⟨iu,hl,rfl⟩:=fZ b6;simpa using hl)
ext T;refine⟨λH=>fZ H,λH=>?_⟩;obtain⟨bC,b6,rfl⟩:=H;have a6:bC∈cP.map (q n.symm):=by rw[cA];exact b6
obtain⟨iu,hl,ef⟩:=a6;exact(show n bC=iu by rw[<-ef];simp) ▸ hl}
have h8:¬a4<=D l c:=λfh=>hm (λT H=>by have:n T∈D l c:=fh ⟨T,H,rfl⟩;rw[<-cX] at this;obtain⟨f2,e4,ef⟩:=this;exact n.injective ef ▸ e4)
let dh:=a4 ⊓ D l c;let cQ:aj l (u l c):=dh.comap (A c)
have iY:cQ.map (A c)=dh:=by{
ext T;exact⟨λ⟨f2,e4,ef⟩=>ef ▸ e4,λ⟨a6,bE⟩=>by{
have eL:A c (S c T)=T:=by ext m;refine av (by simpa[A,az] using (bE:T (o c)=0).symm) (λj=>by simp[A,S]) m
exact⟨S c T,show A c (S c T)∈dh by rw[eL];exact⟨a6,bE⟩,eL⟩}⟩}
have mY:U l dh+1=U l a4:=by{
have iA:a4 ⊔ D l c=⊤:=by have lW:D l c<a4 ⊔ D l c:=f9 dG λeL=>h8 (eg.trans (Eq.symm eL).le);have lw:=fT lW;rw[bR] at lw;exact jI (by have:=dz (a4 ⊔ D l c);rw[a5] at this ⊢;omega)
have hH:=df a4 (D l c);rw[iA,bF,a5,bR] at hH;dsimp[dh];omega}
have jE:a4 ⊓ (aZ y).map (A c)=⊥:=by{
have gJ:a0 aH ((aZ y).map (A c)):=gj (fA ck eK);have mN:=mS fK gd gJ;by_contra hY;have eL:=ju _ mN hY fc;have mT:a4<=D l c:=by rw[<-eL];exact inf_le_right.trans λT ⟨_,_,ef⟩=>ef ▸ (by simp[az,A])
exact h8 mT}
have lX:((y.map (A c)).filter λd=>decide (d∈a4)).length=aG y cQ:=by{
induction y with
| nil=>simp[aG]
| cons d ce cs=>{
simp only[a9,br,aG] at cs ⊢;have gB:A c d∈a4 ↔ d∈cQ:=⟨λaU=>⟨aU,by simp[az,A]⟩,λaU=>aU.1⟩
by_cases L:d∈cQ
{rw[aw (by simp[gB.mpr L]),aw (by simp[L]),ct,ct,cs]}
{rw[al (by simp[show A c d ∉ a4 from λaU=>L (gB.mp aU)]),al (by simp[L]),cs]}}}
have gl:aG aH a4=(if cT∈a4 then 1 else 0)+(if c0∈a4 then 1 else 0)+(if cZ∈a4 then 1 else 0)+aG y cQ:=by{
have dA:=(eE.filter (λd=>decide (d∈a4))).length_eq;simp only[aG] at dA ⊢;rw[dA];simp only[br]
by_cases kt:cT∈a4<;>by_cases mG:c0∈a4<;>by_cases mV:cZ∈a4<;>
 simp only[kt,mG,mV,dO,c3,cx,↓reduceIte,ct,lX]<;>
 simp only[aG] at*<;>omega}
by_cases iJ:U l a4=1
{
have jK:cQ=⊥:=lP.mp (by{
have h2:dp (A (K:=l) c):=λa b aU=>by ext j;simpa[A] using ao aU j.castSucc
rw[<-cu h2 cQ,iY];omega})
have lC:aG y cQ=0:=by rw[jK];simp only[aG];rw[iI.mpr λd L=>by simp[ck d L]];rfl
have iZ:aG aH a4=2:=by rw[gd,iJ]
have lZ:(cT∈a4/\c0∈a4/\cZ ∉ a4)\/(cT∈a4/\cZ∈a4/\c0 ∉ a4)\/(c0∈a4/\cZ∈a4/\cT ∉ a4):=by by_cases a6:cT∈a4<;>by_cases bE:c0∈a4<;>by_cases dV:cZ∈a4<;>simp[a6,bE,dV,lC,iZ] at gl<;>simp[a6,bE,dV]
have h3:∀(bZ b0 bg:u l (c+1)),aH.Perm (bZ::b0::bg::y.map (A c))->(bZ ∉ D l c/\b0 ∉ D l c/\bg ∉ D l c)->bZ∈a4->b0∈a4->bg ∉ a4->∃db∈Y (v::F 3 e) w (x-1),M db=0/\ai 9 (Q (q n) db)=α/\(∀E:aj l (u l (c+1)),U l E+1=c+1->E≠k->∀I,aq E (w-(x-1)+1-z (F 3 e) E) (db I)):=by{
intro bZ b0 bg dT ⟨fp,fr,ff⟩ h4 i2 ns;refine hA bZ b0 bg dT ⟨fp,fr,ff⟩ ?_;dsimp only;let dx:=bZ (o c);let dU:=b0 (o c);let dD:=bg (o c);let bv:=dx⁻¹•bZ;let dl:=dU⁻¹•b0;let dc:=dD⁻¹•bg;have f3:dx≠0:=by simpa[dx,az] using fp
have a8:bv (o c)=1:=by simp[bv,dx,b4 f3]
let s:=da bv a8;let p:=S c (s dl);let cv:=S c (s dc);have e9:dx≠0:=f3;have el:dU≠0:=by simpa[dU,az] using fr
have d3:dD≠0:=by simpa[dD,az] using ff
have k4:dl=bv:=by{
have lf:bv∈a4:=ay _ _ h4;have ka:dl∈a4:=ay _ _ i2;have kH:cp l {bv}=a4:=dy (eR.mpr (mz.mpr lf)) (by rw[gy (λH=>by have:=ao H (o c);simp[a8] at this),iJ]);obtain⟨t,fH⟩:=hD.mp (kH.symm ▸ ka);have lY:t=1:=by have:=ao fH (o c);simp[a8,show dl (o c)=1 by simp[dl,dU,b4 el]] at this;exact this
rw[<-fH,lY,bI]}
have fI:p=0:=by ext j;simp[p,k4,s,gF bv a8,S,b8 (aO j)]
have hG:cv ∉ aZ y:=λky=>by{
have lM:dc∈a4 ⊔ (aZ y).map (A c):=by{
have lF:s dc=Z (o c) 1+A c cv:=by ext m;refine av (by simp[s,fx,dc,dD,b4 d3,A]) (λj=>by simp[cv,S,A,b8 (aO j)]) m
have ng:dc=bv+A c cv:=s.injective (by rw[lF,bY,show s bv=Z (o c) 1 from gF bv a8,show s (A c cv)=A c cv from gx bv a8 _ (by simp[az,A])]);rw[ng];exact aE _ (gv (ay _ _ h4)) (iB ⟨cv,ky,rfl⟩)}
have gJ:a0 aH ((aZ y).map (A c)):=gj (fA ck eK);have jW:=kN fK gd gJ
have lx:bg∈a4 ⊔ (aZ y).map (A c):=by rw[show bg=dD•dc by simp[dc,dD,bu,es d3]];exact ay _ _ lM
have ny:aG aH (a4 ⊔ (aZ y).map (A c))>=aG aH a4+aG aH ((aZ y).map (A c))+1:=by{
have ir:=(dT.filter (λd=>decide (d∈a4 ⊔ (aZ y).map (A c)))).length_eq
have jb:((y.map (A c)).filter λd=>decide (d∈(aZ y).map (A c))).length=aG y (aZ y):=by{
let hR:=(aZ y).map (A c)
have gz:∀j:ae (u l c),((j.map (A c)).filter λd=>decide (d∈hR)).length=aG j (aZ y):=λj=>by{
induction j with | nil=>simp[aG] | cons d ce cs=>{
simp only[a9,br,aG] at cs ⊢;have eB:A c d∈hR ↔ d∈aZ y:=⟨λ⟨bC,b6,cF⟩=>(show bC=d by ext x;simpa[A] using ao cF x.castSucc) ▸ b6,λaU=>⟨d,aU,rfl⟩⟩
by_cases L:d∈aZ y
{rw[aw (by simp[eB.mpr L]),aw (by simp[L]),ct,ct,cs]}
{rw[al (by simp[show A c d ∉ hR from λaU=>L (eB.mp aU)]),al (by simp[L]),cs]}}}
exact gz y}
have kW:aG aH ((aZ y).map (A c))=aG y (aZ y):=by have io:=(dT.filter (λd=>decide (d∈(aZ y).map (A c)))).length_eq;simp only[aG] at io ⊢;rw[io];simp only[br,show bZ ∉ (aZ y).map (A c) from λ⟨_,_,cF⟩=>fp (cF ▸ (by simp[az,A])),show b0 ∉ (aZ y).map (A c) from λ⟨_,_,cF⟩=>fr (cF ▸ (by simp[az,A])),show bg ∉ (aZ y).map (A c) from λ⟨_,_,cF⟩=>ff (cF ▸ (by simp[az,A])),c3,cx,↓reduceIte,jb,aG]
have lk:((y.map (A c)).filter λd=>decide (d∈(aZ y).map (A c))).length<=((y.map (A c)).filter λd=>decide (d∈a4 ⊔ (aZ y).map (A c))).length:=by{
have mP:∀j:ae (u l (c+1)),(j.filter λd=>decide (d∈(aZ y).map (A c))).length<=(j.filter λd=>decide (d∈a4 ⊔ (aZ y).map (A c))).length:=λj=>by{
induction j with
| nil=>simp
| cons d ce cs=>{
simp only[br]
by_cases L:d∈(aZ y).map (A c)
{rw[aw (by simp[L]),aw (by simp[iB L]),ct,ct];omega}
{
rw[al (by simp[L])];by_cases iQ:d∈a4 ⊔ (aZ y).map (A c)
{rw[aw (by simp[iQ]),ct];omega}
{rw[al (by simp[iQ])];exact cs}}}}
exact mP _}
simp only[aG] at ir ⊢;rw[ir];simp only[br,gv h4,gv i2,lx,dO,↓reduceIte];simp only[ct];have mW:=lk;rw[jb] at mW;have bE:(aH.filter λd=>decide (d∈a4)).length=2:=(au gO (nn λd _=>decide_eq_decide.mpr Iff.rfl)).trans iZ;have n4:(aH.filter λd=>decide (d∈(aZ y).map (A c))).length=aG y (aZ y):=(au gO (nn λd _=>decide_eq_decide.mpr Iff.rfl)).trans kW;simp only[aG] at*;omega}
have g3:=df a4 ((aZ y).map (A c));rw[jE,eA,aW] at g3;simp only[a0] at gd gJ jW;omega}
have lD:cv≠0:=λH=>hG (by rw[H];exact ap _)
cases c with
| zero=>exact False.elim (lD (Subsingleton.elim _ _))
| succ hk=>{
obtain⟨e6,g8,ij,lG,bG,hQ,fF⟩:=ie y ck eK gV (λeN gi ek ew mh=>ga hk (by omega) eN gi ek ew mh) cv hG fM dF
exact⟨Or.inr hG,e6,g8,ij,⟨-bG,bP _ hQ,by rw[fF,cc];abel⟩,⟨λdS eU=>if dS=0/\eU=0 then e6 else 0,by simp,
 λdS eU _=>by{
dsimp only;by_cases aU:dS=0/\eU=0
{rw[aw aU];rcases aU with⟨rfl,rfl⟩;simpa using g8}
{rw[al aU];exact ap _}},
 λdS eU a6 _=>by{
dsimp only;rw[al (by rintro⟨rfl,rfl⟩;omega)]
by_cases l3:dS=1/\eU=0
{
rcases l3 with⟨rfl,rfl⟩
simp only[gN,nW,nJ,lt_self_iff_false,one_ne_zero,false_and,and_self,↓reduceIte,a7,bl,bA,cB];change 0=-G p e6;rw[fI,fl,bA]}
{
by_cases m1:dS=0/\eU=1
{
rcases m1 with⟨rfl,rfl⟩
simp only[gN,nW,nJ,lt_self_iff_false,one_ne_zero,and_false,and_self,↓reduceIte,a7,bl,bA,dQ];rw[lG,bA]}
{
simp only[show¬(dS=0/\eU=0) by omega,show¬(dS-1=0/\eU=0) by omega,show¬(dS=0/\eU-1=0) by omega,↓reduceIte,a7,bl,bA,cB]
split_ifs<;>simp}}},
 by simp[fI,fl,bl]⟩⟩}}
rcases lZ with⟨a6,bE,dV⟩|⟨a6,dV,bE⟩|⟨bE,dV,a6⟩
{exact h3 cT c0 cZ eE dr a6 bE dV}
{exact h3 cT cZ c0 (eE.trans (ei.cons _ (ei.swap _ _ _))) ⟨dr.1,dr.2.2,dr.2.1⟩ a6 dV bE}
{exact h3 c0 cZ cT (eE.trans ((ei.swap _ _ _).trans (ei.cons _ (ei.swap _ _ _)))) ⟨dr.2.1,dr.2.2,dr.1⟩ bE dV a6}}
{
have nC:U l cQ=U l dh:=by{
have h2:dp (A (K:=l) c):=λa b aU=>by ext j;simpa[A] using ao aU j.castSucc
rw[<-cu h2 cQ,iY]}
have kT:¬a0 aH dh:=λfH=>by{
have mu:dh≠⊥:=λgD=>by rw[gD,eA] at mY;omega
exact h8 ((ju dh fH mu fc) ▸ inf_le_right)}
have oa:aG y cQ<=2*U l dh-1:=by{
have fh:=fK dh;unfold a0 at kT
have nu:aG aH dh=aG y cQ:=by{
have dA:=(eE.filter (λd=>decide (d∈dh))).length_eq
have k0:((y.map (A c)).filter λd=>decide (d∈dh)).length=aG y cQ:=by{
have gz:∀j:ae (u l c),((j.map (A c)).filter λd=>decide (d∈dh)).length=aG j cQ:=λj=>by{
induction j with
| nil=>simp[aG]
| cons d ce cs=>{
simp only[a9,br,aG] at cs ⊢;have gB:A c d∈dh ↔ d∈cQ:=Iff.rfl
by_cases L:d∈cQ
{rw[aw (by simp[gB.mpr L]),aw (by simp[L]),ct,ct,cs]}
{rw[al (by simp[show A c d ∉ dh from λaU=>L (gB.mp aU)]),al (by simp[L]),cs]}}}
exact gz y}
simp only[aG] at dA ⊢;rw[dA];simp only[br,show cT ∉ dh from λaU=>dr.1 aU.2,show c0 ∉ dh from λaU=>dr.2.1 aU.2,show cZ ∉ dh from λaU=>dr.2.2 aU.2,c3,cx,↓reduceIte,k0];rfl}
omega}
have n2:aG aH a4=2*U l a4:=gd;have hB:cT∈a4:=by by_contra aU;split_ifs at gl<;>omega
have is:c0∈a4:=by by_contra aU;split_ifs at gl<;>omega
have iM:cZ∈a4:=by by_contra aU;split_ifs at gl<;>omega
have km:aG y cQ+1=2*U l cQ:=by simp[hB,is,iM] at gl;omega
have ig:cQ ⊓ aZ y=⊥:=ft.mpr λT ⟨hz1,hz2⟩=>by have cA:A c T=0:=(eG _).mp (jE ▸ (show A c T∈a4 ⊓ (aZ y).map (A c) from ⟨hz1.1,⟨T,hz2,rfl⟩⟩));ext j;simpa[A] using ao cA j.castSucc
refine hA cT c0 cZ eE dr ?_;dsimp only;let dx:=cT (o c);let dU:=c0 (o c);let dD:=cZ (o c);let bv:=dx⁻¹•cT;let dl:=dU⁻¹•c0;let dc:=dD⁻¹•cZ;have f3:dx≠0:=by simpa[dx,az] using dr.1
have a8:bv (o c)=1:=by simp[bv,dx,b4 f3]
let s:=da bv a8;let p:=S c (s dl);let cv:=S c (s dc);have e9:dx≠0:=f3;have el:dU≠0:=by simpa[dU,az] using dr.2.1
have d3:dD≠0:=by simpa[dD,az] using dr.2.2
have i0:p∈cQ:=by{
have ez:A c p=dl-bv:=by ext m;refine av (by simp[A,show dl (o c)=1 by simp[dl,dU,b4 el],a8]) (λj=>by simp[A,p,s,da,S,a8,show dl (o c)=1 by simp[dl,dU,b4 el]]) m
exact⟨ez ▸ bQ _ (ay _ _ is) (ay _ _ hB),by simp[az,A]⟩}
have iU:cv∈cQ:=by{
have ez:A c cv=dc-bv:=by ext m;refine av (by simp[A,show dc (o c)=1 by simp[dc,dD,b4 d3],a8]) (λj=>by simp[A,cv,s,da,S,a8,show dc (o c)=1 by simp[dc,dD,b4 d3]]) m
exact⟨ez ▸ bQ _ (ay _ _ iM) (ay _ _ hB),by simp[az,A]⟩}
have hq:=iO cT c0 cZ eE dr
have hu:p ∉ aZ y\/cv ∉ aZ y:=by{
rcases hq with fI | hf
{left;intro e2;exact fI ((eG _).mp (ig ▸ (show p∈cQ ⊓ aZ y from ⟨i0,e2⟩)))}
{right;intro e2;exact hf ((eG _).mp (ig ▸ (show cv∈cQ ⊓ aZ y from ⟨iU,e2⟩)))}}
refine⟨hu,α,fM,dF,⟨0,ap _,by simp[a7]⟩,?_⟩;exact(kP c (λhi m5=>ga hi (by omega)) (U l cQ) c (dR c) y ck eK i1 (w-10) (x-2) gV cQ rfl (Or.inr ⟨ig,km⟩)).1 α fM dF p i0 cv iU}}}
by_cases ji:aZ e=⊥
{
let v:u l (c+1):=Z (o c) 1
have dI:v≠0:=λH=>by have:=ao H (o c);simp[v] at this
have hw:∀t:ℕ,HasCohom (aD t v++F 3 e) w x->HasCohom (aD (t+1) v++F 3 e) w x:=by{
intro t ⟨cd,cM,dZ,bX⟩
by_cases g6:t=0
{
subst g6;simp only[kp,fq] at cM bX ⊢
refine⟨cd,eT v _ w x cM,dZ,λd8=>bX ?_⟩;refine j6 e c7 v dI fw (λk cJ c9 n cX eh=>?_) cM d8;let bK:=ab (e.map (q n));have dJ:ab ((F 3 e).map (q n))=F 3 bK:=by rw[bT,dY]
have ck:∀d∈bK,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have hb:ak bK+2<=ak e+z e k:=by have a6:=d1 (e.map (q n));rwa[c8 n e,<-cX,bw] at a6
have ha:=gh k cJ;rw[dJ,bc];refine⟨λfi dn=>by have:=du bK ck _ _ dn;omega,λg2 g4 α eM dF=>?_⟩
by_cases ev:aS (F 3 bK) (w-3*z e k-1) (x-2) α
{exact Or.inl ev}
{
right
have gq:=du bK ck _ _ ⟨α,eM,dF,ev⟩;have dN:z e k=3:=by omega
have fe:ak bK=ak e+1:=by omega
have ep:fg k:=⟨cJ,dN,by omega,n,cX,fe,by rw[show w-3*z e k-1=w-10 by omega] at eM ev;exact⟨α,eM,dF,ev⟩⟩;have gm:w-3*z e k-1=w-10:=by omega
have hI:α∈Y (F 3 bK) (w-10) (x-2):=by rwa[gm] at eM
have hy:¬aS (F 3 bK) (w-10) (x-2) α:=by rwa[gm] at ev
obtain⟨db,hX,h5,ku,hz⟩:=iq k ep n cX v c9 eh (Or.inl ji) (by omega) α (by rw[dJ];exact hI) dF (by rw[dJ];exact hy);exact⟨db,hX,h5,by rwa[dN],hz⟩}}
{
refine⟨cd,eT v _ w x cM,dZ,λd8=>bX ?_⟩
refine h9 _ (λd L=>by rcases di.mp L with a6 | bE;rw[dg a6];exact dI;exact aX 3 c7 d bE) v dI w x fw (λk cJ c9 n cX eh=>?_) cM d8;let bK:=ab (e.map (q n))
have dJ:ab ((aD t v++F 3 e).map (q n))=F 3 bK:=by rw[eH,fD,fn,hE,eh,fz,al (by simp[az]),fq,show (F 3 e).map ⇑n=F 3 (e.map (q n)) from bT 3 (q n) e,dY]
have ck:∀d∈bK,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have hb:ak bK+2<=ak e+z e k:=by have a6:=d1 (e.map (q n));rwa[c8 n e,<-cX,bw] at a6
have jc:z (aD t v++F 3 e) k=3*z e k+t:=by rw[bB,cN,al c9,bc];omega
have ha:=gh k cJ;rw[dJ];exact⟨λfi dn=>by have:=du bK ck _ _ dn;omega,λg2 g4 dn=>by have:=du bK ck _ _ dn;omega⟩}}
have fP:∀i:ℕ,HasCohom (aD i v++F 3 e) w x:=λi=>by induction i with | zero=>simpa using ey | succ i gp=>exact hw i gp
exact hV v dI (fP (w+1))}
{
classical
let jp:=af.filter λdv:aj l (u l (c+1))=>a0 e dv/\dv≠⊥;have lL:jp.Nonempty:=⟨aZ e,ad.mpr ⟨aB _,fA c7 hJ,ji⟩⟩;obtain⟨dv,kG,kK⟩:=jp.exists_min_image (λcP=>U l cP) lL;have⟨hU_t,hU_ne⟩:=(ad.mp kG).2
have k3:∀cP,a0 e cP->cP≠⊥->cP<=dv->cP=dv:=λcP gK hC fZ=>
 dy fZ (dk (d6 fZ) (kK cP (ad.mpr ⟨aB _,gK,hC⟩)))
have fY:∃v∈dv,v≠0:=by by_contra dK;push Not at dK;exact hU_ne (ft.mpr λJ cI=>dK J cI)
obtain⟨v,hS,dI⟩:=fY
have hw:∀t:ℕ,HasCohom (aD t v++F 3 e) w x->HasCohom (aD (t+1) v++F 3 e) w x:=by{
intro t ⟨cd,cM,dZ,bX⟩
by_cases g6:t=0
{
subst g6;simp only[kp,fq] at cM bX ⊢
refine⟨cd,eT v _ w x cM,dZ,λd8=>bX ?_⟩;refine j6 e c7 v dI fw (λk cJ c9 n cX eh=>?_) cM d8;let bK:=ab (e.map (q n));have dJ:ab ((F 3 e).map (q n))=F 3 bK:=by rw[bT,dY]
have ck:∀d∈bK,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have hb:ak bK+2<=ak e+z e k:=by have a6:=d1 (e.map (q n));rwa[c8 n e,<-cX,bw] at a6
have ha:=gh k cJ;rw[dJ,bc];refine⟨λfi dn=>by have:=du bK ck _ _ dn;omega,λg2 g4 α eM dF=>?_⟩
by_cases ev:aS (F 3 bK) (w-3*z e k-1) (x-2) α
{exact Or.inl ev}
{
right
have gq:=du bK ck _ _ ⟨α,eM,dF,ev⟩;have dN:z e k=3:=by omega
have fe:ak bK=ak e+1:=by omega
have ep:fg k:=⟨cJ,dN,by omega,n,cX,fe,by rw[show w-3*z e k-1=w-10 by omega] at eM ev;exact⟨α,eM,dF,ev⟩⟩;have gm:w-3*z e k-1=w-10:=by omega
have hI:α∈Y (F 3 bK) (w-10) (x-2):=by rwa[gm] at eM
have hy:¬aS (F 3 bK) (w-10) (x-2) α:=by rwa[gm] at ev
obtain⟨db,hX,h5,ku,hz⟩:=iq k ep n cX v c9 eh (Or.inr ⟨dv,hU_t,hU_ne,hS,λhm=>c9 (hm hS),k3⟩) (by omega) α (by rw[dJ];exact hI) dF (by rw[dJ];exact hy);exact⟨db,hX,h5,by rwa[dN],hz⟩}}
{
refine⟨cd,eT v _ w x cM,dZ,λd8=>bX ?_⟩
refine h9 _ (λd L=>by rcases di.mp L with a6 | bE;rw[dg a6];exact dI;exact aX 3 c7 d bE) v dI w x fw (λk cJ c9 n cX eh=>?_) cM d8;let bK:=ab (e.map (q n))
have dJ:ab ((aD t v++F 3 e).map (q n))=F 3 bK:=by rw[eH,fD,fn,hE,eh,fz,al (by simp[az]),fq,show (F 3 e).map ⇑n=F 3 (e.map (q n)) from bT 3 (q n) e,dY]
have ck:∀d∈bK,d≠0:=λd L H=>by obtain⟨J,cI,rfl⟩:=ba.mp L;obtain⟨dM,dC⟩:=co.mp cI;obtain⟨bC,b6,rfl⟩:=ba.mp dM;exact c7 bC b6 (n.injective (by ext i;refine av (by simpa[az] using cf dC) (λj=>by simpa[S] using ao H j) i))
have hb:ak bK+2<=ak e+z e k:=by have a6:=d1 (e.map (q n));rwa[c8 n e,<-cX,bw] at a6
have jc:z (aD t v++F 3 e) k=3*z e k+t:=by rw[bB,cN,al c9,bc];omega
have ha:=gh k cJ;rw[dJ];exact⟨λfi dn=>by have:=du bK ck _ _ dn;omega,λg2 g4 dn=>by have:=du bK ck _ _ dn;omega⟩}}
have fP:∀i:ℕ,HasCohom (aD i v++F 3 e) w x:=λi=>by induction i with | zero=>simpa using ey | succ i gp=>exact hw i gp
exact hV v dI (fP (w+1))}}}}
theorem theorem_ajt_all (c:Type) [bb c] [cR c] (k:4<=fL c) (d:ℕ) (h:d5 (Fin d) (Fin d) c) (n:IsUnit h.det):
 ∃j i:Fin d->c,(∀e,j e≠0)/\(∀e,i e≠0)/\h.mulVec j=i:=by{
have:cV (cH 5):=⟨by decide⟩;exact lx (λp _ hp7=>kv (by omega) (mF hp7)) (kv (by decide) mm)
 c k d h n}
end
end AJT
