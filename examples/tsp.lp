% Travelling salesman: the shortest round trip that visits every city once.
% Input: city/1 and dist(From,To,Distance). The tour starts and ends at city 1.
{ tour(X,Y) } :- dist(X,Y,_).
:- city(X), not 1 = #count { Y : tour(X,Y) }.
:- city(Y), not 1 = #count { X : tour(X,Y) }.
reached(1).
reached(Y) :- reached(X), tour(X,Y).
:- city(X), not reached(X).
#minimize { D,X,Y : tour(X,Y), dist(X,Y,D) }.
#show tour/2.
