% Minimum dominating set: fewest nodes such that every node is chosen or next to a chosen one.
% Input: node/1 and edge/2 (read as undirected).
adjacent(X,Y) :- edge(X,Y).
adjacent(Y,X) :- edge(X,Y).
{ in(X) } :- node(X).
dominated(X) :- in(X).
dominated(Y) :- in(X), adjacent(X,Y).
:- node(X), not dominated(X).
#minimize { 1,X : in(X) }.
#show in/1.
