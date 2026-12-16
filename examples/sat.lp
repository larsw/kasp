% Satisfiability: every assignment that makes all clauses true.
% Input: var/1, clause/1, pos(Clause,Var) for a variable in a clause, neg(Clause,Var) for its negation.
{ true(V) } :- var(V).
satisfied(C) :- pos(C,V), true(V).
satisfied(C) :- neg(C,V), not true(V).
:- clause(C), not satisfied(C).
#show true/1.
