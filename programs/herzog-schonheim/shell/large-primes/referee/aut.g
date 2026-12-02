# Lemma A1 inputs: |Aut(F)| and |Z(F)| for the three cores.
for F in [AlternatingGroup(5), SL(2,5), AlternatingGroup(6)] do
  Print(StructureDescription(F), " |Aut|=", Size(AutomorphismGroup(F)),
        " |Z|=", Size(Centre(F)), " primes(|Aut|)=", Set(Factors(Size(AutomorphismGroup(F)))), "\n");
od;
QUIT;
