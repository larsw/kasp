% Maximum satisfiability: an assignment that makes as many clauses true as possible.
% Same input as sat.lp.
{ true(V) } :- var(V).
satisfied(C) :- pos(C,V), true(V).
satisfied(C) :- neg(C,V), not true(V).
#minimize { 1,C : clause(C), not satisfied(C) }.
#show true/1.
