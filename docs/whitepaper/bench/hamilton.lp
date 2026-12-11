% Hamiltonian cycle on a k x k grid: reachability through the chosen edges is a positive
% loop, so the solver's unfounded-set propagation does the work.
#const k = 6.
cell(1..k,1..k).
adj(X,Y,X+1,Y) :- cell(X,Y), X < k.
adj(X,Y,X,Y+1) :- cell(X,Y), Y < k.
adj(X2,Y2,X1,Y1) :- adj(X1,Y1,X2,Y2).
{ in(X1,Y1,X2,Y2) } :- adj(X1,Y1,X2,Y2).
:- cell(X,Y), not 1 = #count{ X2,Y2 : in(X,Y,X2,Y2) }.
:- cell(X,Y), not 1 = #count{ X1,Y1 : in(X1,Y1,X,Y) }.
reached(1,1).
reached(X2,Y2) :- reached(X1,Y1), in(X1,Y1,X2,Y2).
:- cell(X,Y), not reached(X,Y).
#show in/4.
