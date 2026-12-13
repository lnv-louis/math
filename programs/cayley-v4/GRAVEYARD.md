# GRAVEYARD

- {id: V1, idea: "double a Hamiltonian cycle of Cay(G/G') into Cay(G/N)", why_dead: "voltage is w^2 = e since G' has exponent 2"}
- {id: V2, idea: "Morris's connected sums used literally in G/N", why_dead: "translate cC0 holds [cg](t), not [gc](t); square closes in G/N only when [c,t] in N. Fixed by Lemma 3.4 (y' = g c g^-1 y)"}
- {id: V3, idea: "2-generated comb as the only base, every other generator a level", why_dead: "needs the usable-label graph connected; GM base avoids it"}
- {id: V4, idea: "Lemma 5.2 for arbitrary 3-edge-colourings of K_n", why_dead: "false for K_6, K_7 (tests/col.py); bilinearity is needed"}
- {id: V5, idea: "same mechanism for non-central G' = V4 with |G:C(G')| = 2 (N0 = G' meet Z(G) forced)", why_dead: "many such groups are 2-generated (32#6-8, 64#4,5,23-25,30, 96#49-51), so no base pair in S minus {c}; random irredundant S often has no pair with [s,t] = z0 (tests/branch2_explore.g). Needs a direct 2-generator construction"}
